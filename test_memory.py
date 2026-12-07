#!/usr/bin/env python3
"""Unit and integration tests for Vyn Memory (`server.py`)."""
from __future__ import annotations

import base64
import hashlib
import importlib.util
import io
import json
import os
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from http.server import ThreadingHTTPServer
from pathlib import Path


def _load_server():
    here = Path(__file__).resolve().parent
    spec = importlib.util.spec_from_file_location("vyn_memory_server", here / "server.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules["vyn_memory_server"] = mod
    spec.loader.exec_module(mod)
    return mod


class TestVynMemory(unittest.TestCase):
    def setUp(self) -> None:
        self.tmpdir = tempfile.TemporaryDirectory()
        self.root = Path(self.tmpdir.name)
        self.data_dir = self.root / "data"
        self.vault_dir = self.root / "vault"
        self.env_patch = {
            "MEMORY_DATA_DIR": str(self.data_dir),
            "MEMORY_VAULT_DIR": str(self.vault_dir),
            "MEMORY_OWNER_TOKEN": "tok-owner-test",
            "MEMORY_HERMES_TOKEN": "tok-hermes-test",
            "MEMORY_CLAUDE_TOKEN": "tok-claude-test",
            "MEMORY_CHATGPT_TOKEN": "tok-chatgpt-test",
            "MEMORY_ANTIGRAVITY_TOKEN": "tok-antigravity-test",
            "MEMORY_PUBLIC_URL": "https://memory.example.com",
            "OMNI_PUBLIC_URL": "https://omni.example.com",
            "MEMORY_ADMIN_EMAILS": "owner@example.com",
            "MEMORY_SETTINGS": str(Path(__file__).resolve().parent / "settings.example.json"),
        }
        self._old_env = {k: os.environ.get(k) for k in self.env_patch}
        os.environ.update(self.env_patch)
        self.srv = _load_server()
        self.conn = self.srv.open_db()
        # Starter notes a deployment ships in its own vault template.
        for rel in ("career/00-Read-Before-Interview.md", "career/company/README.md"):
            (self.vault_dir / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.vault_dir / rel).write_text(f"---\ntitle: {Path(rel).stem}\n---\n\n# {Path(rel).stem}\n\n| Scope | Focus |\n| :--- | :--- |\n| `career/company/acme` | Example |\n", encoding="utf-8")
        self.srv.seed_initial_scaffold(self.conn)

    def tearDown(self) -> None:
        self.conn.close()
        for k, v in self._old_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        self.tmpdir.cleanup()

    def test_scope_normalization_and_hermes_subagent_permissions(self) -> None:
        self.assertEqual(self.srv.normalize_scope(""), "shared")
        self.assertEqual(self.srv.normalize_scope("career"), "career")
        self.assertEqual(self.srv.normalize_scope("interview-prep"), "career")
        self.assertEqual(self.srv.normalize_scope("projects/interview-prep"), "career")
        self.assertEqual(self.srv.normalize_scope("embedded"), "career/embedded")
        self.assertEqual(self.srv.normalize_scope("c"), "career/embedded/c")
        self.assertEqual(self.srv.normalize_scope("linux"), "career/embedded/linux")
        self.assertEqual(self.srv.normalize_scope("os"), "career/embedded/os")
        self.assertEqual(self.srv.normalize_scope("system-design"), "career/embedded/system-design")
        self.assertEqual(self.srv.normalize_scope("career/embedded/rtos-concurrency"), "career/embedded/rtos-concurrency")
        self.assertEqual(self.srv.normalize_scope("company"), "career/company")
        self.assertEqual(self.srv.normalize_scope("companies"), "career/company")
        self.assertEqual(self.srv.normalize_scope("acme"), "career/company/acme")
        self.assertEqual(self.srv.normalize_scope("acmee"), "career/company/acme")
        self.assertEqual(self.srv.normalize_scope("career/companies/acmee"), "career/company/acme")
        self.assertEqual(self.srv.normalize_scope("projects/System Design"), "projects/system-design")
        self.assertEqual(self.srv.normalize_scope("claude"), "agents/claude")
        self.assertEqual(self.srv.normalize_scope("agents/hermes"), "agents/hermes")
        self.assertEqual(self.srv.normalize_scope("main"), "agents/default")
        self.assertEqual(self.srv.normalize_scope("default"), "agents/default")
        self.assertEqual(self.srv.normalize_scope("upgrade"), "agents/upgrade")
        self.assertEqual(self.srv.normalize_scope("hermes/reviewer"), "agents/reviewer")
        self.assertEqual(self.srv.normalize_scope("agents/gotchas"), "agents/gotchas")
        self.assertNotIn("alien-x", self.srv.HERMES_SUBAGENTS)

        # Everyone (including Hermes sub-agents) can write to career/*, shared, and projects/*
        for actor in ("claude", "chatgpt", "hermes", "hermes/default", "hermes/upgrade", "hermes/reviewer", "antigravity", "owner"):
            self.srv.check_write_permission(actor, "shared")
            self.srv.check_write_permission(actor, "career")
            self.srv.check_write_permission(actor, "career/embedded/linux")
            self.srv.check_write_permission(actor, "career/company/acme")
            self.srv.check_write_permission(actor, "projects/vynstack")

        # External AI tools can write ONLY their own agents/<tool> scope
        for actor in ("claude", "chatgpt", "antigravity"):
            self.srv.check_write_permission(actor, f"agents/{actor}")

        # Hermes sub-agents can write their own agents/<subagent> scope AND shared Hermes folders
        self.srv.check_write_permission("hermes/default", "agents/default")
        self.srv.check_write_permission("hermes/upgrade", "agents/upgrade")
        self.srv.check_write_permission("hermes/upgrade", "agents/gotchas")
        self.srv.check_write_permission("hermes/upgrade", "agents/decisions")
        self.srv.check_write_permission("hermes/reviewer", "agents/reviewer")

        # Cross-subagent and cross-agent write is strictly forbidden (403)
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("hermes/upgrade", "agents/reviewer")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("hermes/reviewer", "agents/upgrade")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("hermes/upgrade", "agents/claude")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("claude", "agents/upgrade")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("claude", "agents/gotchas")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("chatgpt", "agents/antigravity")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.check_write_permission("owner", "personal/goals")

    def test_temporal_fact_validity_superseding_and_invalidation(self) -> None:
        # 1. Claude records an interview weakness in career/embedded/system-design -> valid
        f1_res = self.srv.op_remember_fact(
            self.conn,
            "claude",
            scope="career/embedded/system-design",
            category="weakness",
            subject="Consistent Hashing",
            fact="Needs practice on virtual nodes and rebalance bounds.",
            supersede_subject=True,
        )
        f1 = f1_res["fact"]
        self.assertEqual(f1["status"], "active")
        self.assertEqual(f1["validity"], "valid")
        self.assertTrue(f1["is_valid"])

        # 2. ChatGPT later records strength on the same subject -> automatically marks f1 invalid (superseded)
        f2_res = self.srv.op_remember_fact(
            self.conn,
            "chatgpt",
            scope="career/embedded/system-design",
            category="strength",
            subject="Consistent Hashing",
            fact="Mastered virtual nodes, K-log-N ring lookup, and bounded load.",
            supersede_subject=True,
        )
        f2 = f2_res["fact"]
        self.assertEqual(f2["status"], "active")
        self.assertEqual(f2["validity"], "valid")
        self.assertIn(f1["id"], f2_res["superseded_ids"])

        # 3. Search with validity='valid' returns only f2; validity='invalid' returns f1
        valid_only = self.srv.op_search(self.conn, query="Consistent", validity="valid")
        self.assertEqual([x["id"] for x in valid_only["facts"]], [f2["id"]])

        invalid_only = self.srv.op_search(self.conn, query="Consistent", validity="invalid")
        self.assertEqual([x["id"] for x in invalid_only["facts"]], [f1["id"]])
        self.assertFalse(invalid_only["facts"][0]["is_valid"])
        self.assertEqual(invalid_only["facts"][0]["validity"], "invalid")
        self.assertIsNotNone(invalid_only["facts"][0]["invalidated_at"])

        # 4. Hermes sub-agent (upgrade) writes a fact to agents/upgrade and invalidates it with reason
        fu_res = self.srv.op_remember_fact(
            self.conn,
            "hermes/upgrade",
            scope="agents/upgrade",
            category="decision",
            subject="Chrome CDP Port",
            fact="Use port 9222 for local debugging.",
        )
        fu = fu_res["fact"]
        self.assertEqual(fu["scope"], "agents/upgrade")
        self.assertEqual(fu["author"], "hermes/upgrade")

        # Another Hermes sub-agent (reviewer) CANNOT invalidate upgrade's fact
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.op_forget_fact(self.conn, "hermes/reviewer", fact_id=fu["id"], reason="Wrong subagent")

        # Upgrade CAN invalidate its own fact
        inv_res = self.srv.op_forget_fact(
            self.conn,
            "hermes/upgrade",
            fact_id=fu["id"],
            reason="Port changed to 9223",
            resolution="invalidated",
        )
        self.assertEqual(inv_res["status"], "invalidated")
        self.assertEqual(inv_res["validity"], "invalid")
        self.assertFalse(inv_res["fact"]["is_valid"])
        self.assertEqual(inv_res["fact"]["invalidated_reason"], "Port changed to 9223")

    def test_unified_vault_indexing_graph_links_and_personal_exclusion(self) -> None:
        # 1. Existing Obsidian vault files (e.g. agents/gotchas/, business/) are indexed, while personal/ is skipped
        gotcha_file = self.vault_dir / "agents/gotchas/docker-dns-timeout.md"
        gotcha_file.parent.mkdir(parents=True, exist_ok=True)
        gotcha_file.write_text(
            "---\ntype: gotcha\nsymptom: Container DNS lookup hangs\nagent: upgrade\n---\n\n# Docker DNS Timeout\n\nCheck `/etc/resolv.conf`.\n",
            encoding="utf-8",
        )
        personal_file = self.vault_dir / "personal/goals/private-goal.md"
        personal_file.parent.mkdir(parents=True, exist_ok=True)
        personal_file.write_text("# Strictly Private Goal\n\nSecret personal note.\n", encoding="utf-8")

        search_gotcha = self.srv.op_search(self.conn, query="resolv")
        self.assertTrue(any("agents/gotchas/docker-dns-timeout.md" == n["path"] for n in search_gotcha["notes"]))

        search_personal = self.srv.op_search(self.conn, query="Strictly Private")
        self.assertEqual(len(search_personal["notes"]), 0)
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.op_read_note(self.conn, "personal/goals/private-goal.md")

        # 2. Create a study note with Basic-Memory-style inline observations, relations, and [[wikilink]]
        self.srv.op_write_note(
            self.conn,
            "antigravity",
            path="career/embedded/system-design/System-Design-Notes.md",
            title="System Design Notes",
            content=(
                "## Observations\n\n"
                "- [weakness] Forgot bounded-load consistent hashing tradeoff #caching #ring\n"
                "- [decision] Always clarify read:write ratio in first 2 minutes #framework\n\n"
                "## Relations\n\n"
                "- part_of [[00-Read-Before-Interview]]\n"
                "- relates_to [[agents/gotchas/docker-dns-timeout]]\n"
            ),
            mode="replace",
            tags=["interview", "system-design"],
        )

        note = self.srv.op_read_note(self.conn, "career/embedded/system-design/System-Design-Notes.md")
        self.assertEqual(note["scope"], "career/embedded/system-design")
        self.assertIn("00-read-before-interview", note["outgoing_links"])
        self.assertTrue(any(r["relation"] == "part_of" for r in note["relations"]))
        self.assertEqual(len(note["observations"]), 2)
        self.assertEqual(note["observations"][0]["category"], "weakness")
        self.assertIn("caching", note["observations"][0]["tags"])

        # 1-hop connected note summary includes both linked notes
        connected_paths = [c["path"] for c in note["connected_notes"]]
        self.assertIn("career/00-Read-Before-Interview.md", connected_paths)
        self.assertIn("agents/gotchas/docker-dns-timeout.md", connected_paths)

        # 3. Search inline observations by category and query
        obs_search = self.srv.op_search(self.conn, query="bounded-load", category="weakness")
        self.assertEqual(len(obs_search["observations"]), 1)
        self.assertEqual(obs_search["observations"][0]["source_path"], "career/embedded/system-design/System-Design-Notes.md")

        # 4. Multi-hop context builder (op_build_context)
        ctx = self.srv.op_build_context(self.conn, "career/embedded/system-design/System-Design-Notes.md", depth=1)
        self.assertEqual(ctx["root_note"]["path"], "career/embedded/system-design/System-Design-Notes.md")
        self.assertEqual(len(ctx["connected_notes"]), 2)
        self.assertGreaterEqual(len(ctx["inline_observations"]), 2)

        # 5. Confluence-style knowledge base, TOC outline, breadcrumbs & human-readable math assertions
        dash_html = self.srv.render_dashboard_page(
            self.conn,
            "owner",
            selected_note="career/company/README.md",
            scope_filter="career",
        )
        self.assertIn('class="mobile-tabs"', dash_html)
        self.assertIn('id="tab-reader"', dash_html)
        self.assertIn('class="scope-strip"', dash_html)
        self.assertIn('class="table-wrap"', dash_html)
        self.assertIn('class="tree-group"', dash_html)
        self.assertIn('class="toc-nav"', dash_html)
        self.assertIn('class="breadcrumbs"', dash_html)

        md_rendered = self.srv.render_markdown_html(
            "# Power Budgets\n\n## Sleep Modes\n\nCompare ($\\mu$A sleep vs wall power) and $2^{16}$ with $\\approx 130\\text{ us}$.\n\n1. First step\n2. Second step\n"
        )
        self.assertIn("(µA sleep vs wall power)", md_rendered)
        self.assertNotIn("\\mu", md_rendered)
        self.assertIn("2¹⁶", md_rendered)
        self.assertIn("≈ 130 us", md_rendered)
        self.assertIn("<ol>", md_rendered)
        self.assertIn('id="sec-2-sleep-modes"', md_rendered)
        toc = self.srv.extract_toc_headings("# Power Budgets\n\n## Sleep Modes\n\n### Deep Sleep\n")
        self.assertEqual(len(toc), 2)
        self.assertEqual(toc[0]["id"], "sec-2-sleep-modes")
        self.assertEqual(toc[1]["id"], "sec-3-deep-sleep")

    def test_http_mcp_subagent_header_and_oauth(self) -> None:
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            # 1. Hermes sub-agent header refines actor to hermes/upgrade
            req_upg = urllib.request.Request(
                f"{base}/api/v1/briefing",
                headers={
                    "Authorization": "Bearer tok-hermes-test",
                    "X-Hermes-Subagent": "upgrade",
                },
            )
            with urllib.request.urlopen(req_upg) as resp:
                brief = json.loads(resp.read().decode())
                self.assertEqual(brief["authenticated_actor"], "hermes/upgrade")
                self.assertIn("agents/upgrade", brief["permissions"]["writable_scopes"])

            # 2. Hermes sub-agent upgrade trying to write to agents/reviewer over HTTP returns 403
            bad_write = urllib.request.Request(
                f"{base}/api/v1/remember",
                data=json.dumps({
                    "scope": "agents/reviewer",
                    "fact": "Should be rejected",
                }).encode(),
                headers={
                    "Authorization": "Bearer tok-hermes-test",
                    "X-Hermes-Subagent": "upgrade",
                    "Content-Type": "application/json",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(bad_write)
            self.assertEqual(ctx.exception.code, 403)
            ctx.exception.close()

            # 3. MCP Streamable HTTP with a Bearer header
            mcp_url = f"{base}/mcp"
            call_ok = urllib.request.Request(
                mcp_url,
                data=json.dumps({
                    "jsonrpc": "2.0",
                    "id": 2,
                    "method": "tools/call",
                    "params": {
                        "name": "memory_remember_fact",
                        "arguments": {
                            "scope": "agents/claude",
                            "category": "progress",
                            "subject": "Mock Session #1",
                            "fact": "Completed 45-minute distributed cache design.",
                        },
                    },
                }).encode(),
                headers={"Content-Type": "application/json", "Authorization": "Bearer tok-claude-test"},
                method="POST",
            )
            with urllib.request.urlopen(call_ok) as resp:
                res_ok = json.loads(resp.read().decode())
                self.assertFalse(res_ok["result"]["isError"])

            with urllib.request.urlopen(f"{base}/favicon.ico") as resp:  # public, no login
                self.assertEqual(resp.headers["Content-Type"], "image/x-icon")
                self.assertEqual(resp.read()[:4], b"\x00\x00\x01\x00")

            # 4. OAuth 2.1 + PKCE flow (including RFC 9207 iss + discovery metadata)
            with urllib.request.urlopen(f"{base}/.well-known/oauth-protected-resource") as resp:
                pr_meta = json.loads(resp.read().decode())
            self.assertEqual(pr_meta["scopes_supported"], ["memory"])
            self.assertEqual(pr_meta["authorization_servers"], [self.srv.PUBLIC_URL])

            for well_known in ("/.well-known/oauth-authorization-server", "/.well-known/openid-configuration"):
                with urllib.request.urlopen(f"{base}{well_known}") as resp:
                    as_meta = json.loads(resp.read().decode())
                self.assertEqual(as_meta["issuer"], self.srv.PUBLIC_URL)
                self.assertTrue(as_meta["authorization_response_iss_parameter_supported"])
                self.assertEqual(as_meta["scopes_supported"], ["memory"])

            verifier = "test-pkce-verifier-string-1234567890"
            challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
            auth_form = urllib.parse.urlencode({
                "client_id": "claude-web",
                "redirect_uri": "https://claude.ai/api/mcp/auth_callback",
                "state": "xyz123",
                "code_challenge": challenge,
                "code_challenge_method": "S256",
                "token": "tok-claude-test",
            }).encode()

            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):
                    return None

            opener = urllib.request.build_opener(NoRedirect)
            auth_req = urllib.request.Request(f"{base}/oauth/authorize", data=auth_form, method="POST")
            try:
                opener.open(auth_req)
                self.fail("Expected 302 redirect")
            except urllib.error.HTTPError as e:
                self.assertEqual(e.code, 302)
                loc = e.headers["Location"]
                e.close()
            parsed_loc = urllib.parse.urlparse(loc)
            qs = urllib.parse.parse_qs(parsed_loc.query)
            code = qs["code"][0]
            self.assertEqual(qs["state"], ["xyz123"])
            self.assertEqual(qs["iss"], [self.srv.PUBLIC_URL])

            token_form = urllib.parse.urlencode({
                "grant_type": "authorization_code",
                "code": code,
                "code_verifier": verifier,
                "client_id": "claude-web",
                "redirect_uri": "https://claude.ai/api/mcp/auth_callback",
            }).encode()
            tok_req = urllib.request.Request(f"{base}/oauth/token", data=token_form, method="POST")
            with urllib.request.urlopen(tok_req) as resp:
                tok_data = json.loads(resp.read().decode())
                access_token = tok_data["access_token"]
                self.assertEqual(tok_data["scope"], "memory")

            rest_req = urllib.request.Request(
                f"{base}/api/v1/briefing?scope=agents/claude",
                headers={"Authorization": f"Bearer {access_token}"},
            )
            with urllib.request.urlopen(rest_req) as resp:
                brief = json.loads(resp.read().decode())
                self.assertEqual(brief["authenticated_actor"], "claude")
                self.assertEqual(len(brief["agent_specific_facts"]["agents/claude"]), 1)
        finally:
            httpd.shutdown()
            httpd.server_close()

    def test_security_audit_hardening(self) -> None:
        # 1. Sub-agent privilege override blocked & bare 'hermes' blocked from agents/<subagent>
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.normalize_actor("hermes/upgrade", "reviewer")
        self.assertFalse(self.srv.can_write("hermes", "agents/reviewer"))
        self.assertTrue(self.srv.can_write("hermes", "agents/hermes"))
        self.assertTrue(self.srv.can_write("hermes", "agents/gotchas"))

        # 2. Symlink escape to personal/ or outside vault rejected by sync, read, and write
        personal_dir = self.vault_dir / "personal"
        personal_dir.mkdir(parents=True, exist_ok=True)
        secret_file = personal_dir / "private.md"
        secret_file.write_text("# Top Secret Personal Note\n", encoding="utf-8")

        shared_dir = self.vault_dir / "shared"
        shared_dir.mkdir(parents=True, exist_ok=True)
        symlink_note = shared_dir / "leak.md"
        symlink_note.symlink_to(secret_file)

        self.srv.sync_vault_notes(self.conn)
        indexed_paths = [n["path"] for n in self.srv.op_list_notes(self.conn)["notes"]]
        self.assertNotIn("shared/leak.md", indexed_paths)

        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.op_write_note(
                self.conn,
                "claude",
                path="shared/leak.md",
                content="Attempted overwrite via symlink",
            )
        self.assertEqual(secret_file.read_text(encoding="utf-8"), "# Top Secret Personal Note\n")
        symlink_note.unlink()

        # 3. Frontmatter scope spoofing ignored; scope derived from canonical vault directory
        biz_dir = self.vault_dir / "business"
        biz_dir.mkdir(parents=True, exist_ok=True)
        spoof_file = biz_dir / "spoofed.md"
        spoof_file.write_text(
            "---\ntitle: Spoofed\nscope: shared\n---\n\n# Spoofed Scope\n",
            encoding="utf-8",
        )
        self.srv.sync_vault_notes(self.conn)
        spoof_meta = self.srv.op_read_note(self.conn, "business/spoofed.md")
        self.assertEqual(spoof_meta["scope"], "business")

        # 4. HTTP-level security checks (XSS, Cookie CSRF isolation, OAuth open redirect & PKCE, 413 body limit)
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            # 4a. Owner dashboard carries CSP and framing headers
            dash_req = urllib.request.Request(f"{base}/", headers={"Cookie": "__Host-vyn_memory_token=tok-owner-test"})
            with urllib.request.urlopen(dash_req) as resp:
                html_body = resp.read().decode()
                csp = resp.headers.get("Content-Security-Policy", "")
                self.assertIn("default-src 'none'", csp)
                self.assertEqual(resp.headers.get("X-Frame-Options"), "DENY")
                self.assertEqual(resp.headers.get("X-Content-Type-Options"), "nosniff")
                self.assertIn('action="/"', html_body)
                self.assertIn('href="/apps"', html_body)

            # 4b. Token URLs are gone: /s/<token>/... answers 410 even with a valid token, ?token= is ignored
            for path in ("/s/tok-owner-test/", "/s/tok-claude-test/mcp"):
                with self.assertRaises(urllib.error.HTTPError) as ctx:
                    urllib.request.urlopen(urllib.request.Request(f"{base}{path}"))
                self.assertEqual(ctx.exception.code, 410)
                ctx.exception.close()
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(urllib.request.Request(f"{base}/api/v1/briefing?token=tok-claude-test"))
            self.assertEqual(ctx.exception.code, 401)
            ctx.exception.close()

            # 4c. Ambient browser cookie is rejected on POST /api/v1/remember and GET /api/v1/briefing (CSRF protection)
            csrf_post = urllib.request.Request(
                f"{base}/api/v1/remember",
                data=json.dumps({"scope": "shared", "fact": "CSRF attempt"}).encode(),
                headers={
                    "Cookie": "__Host-vyn_memory_token=tok-owner-test",
                    "Content-Type": "application/json",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(csrf_post)
            self.assertEqual(ctx.exception.code, 401)
            ctx.exception.close()

            csrf_get_api = urllib.request.Request(
                f"{base}/api/v1/briefing",
                headers={"Cookie": "__Host-vyn_memory_token=tok-owner-test"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(csrf_get_api)
            self.assertEqual(ctx.exception.code, 401)
            ctx.exception.close()

            # 4d. Sub-agent override via JSON body when X-Hermes-Subagent is set returns 403
            override_req = urllib.request.Request(
                f"{base}/api/v1/remember",
                data=json.dumps({
                    "subagent": "reviewer",
                    "scope": "agents/reviewer",
                    "fact": "Attempted horizontal sub-agent override",
                }).encode(),
                headers={
                    "Authorization": "Bearer tok-hermes-test",
                    "X-Hermes-Subagent": "upgrade",
                    "Content-Type": "application/json",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(override_req)
            self.assertEqual(ctx.exception.code, 403)
            ctx.exception.close()

            # 4e. OAuth authorize CSP omits form-action 'self' so Chrome allows 302 redirects to redirect_uri
            valid_challenge = base64.urlsafe_b64encode(hashlib.sha256(b"x" * 43).digest()).decode().rstrip("=")
            oauth_get_ok = urllib.request.Request(
                f"{base}/oauth/authorize?client_id=vyn-mcp-test&redirect_uri={urllib.parse.quote('http://127.0.0.1:59631/callback/abc', safe='')}&code_challenge={valid_challenge}&code_challenge_method=S256"
            )
            with urllib.request.urlopen(oauth_get_ok) as resp:
                oauth_csp = resp.headers.get("Content-Security-Policy", "")
                self.assertIn("default-src 'none'", oauth_csp)
                self.assertNotIn("form-action 'self'", oauth_csp)

            class NoRedirectLocal(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):
                    return None

            no_redir_opener = urllib.request.build_opener(NoRedirectLocal)

            # 4g. POST /login sets __Host- cookie and redirects to /?scope=career; agent tokens get 403 on GET /
            login_req = urllib.request.Request(
                f"{base}/login",
                data=urllib.parse.urlencode({"token": "tok-owner-test", "next": "/?scope=career"}).encode(),
                method="POST",
            )
            try:
                no_redir_opener.open(login_req)
                self.fail("Expected 303 redirect on /login")
            except urllib.error.HTTPError as e:
                self.assertEqual(e.code, 303)
                self.assertEqual(e.headers.get("Location"), "/?scope=career")
                self.assertIn("__Host-vyn_memory_token=", e.headers.get("Set-Cookie", ""))
                e.close()

            agent_dash_req = urllib.request.Request(
                f"{base}/",
                headers={"Cookie": "__Host-vyn_memory_token=tok-chatgpt-test"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(agent_dash_req)
            self.assertEqual(ctx.exception.code, 403)
            ctx.exception.close()

            # 4h. OAuth open redirect (non-HTTPS / non-loopback or javascript:) and missing PKCE rejected with 400
            bad_oauth_get = urllib.request.Request(
                f"{base}/oauth/authorize?client_id=x&redirect_uri=http://evil.example.com/cb&code_challenge=abc"
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(bad_oauth_get)
            self.assertEqual(ctx.exception.code, 400)
            ctx.exception.close()

            no_pkce_post = urllib.request.Request(
                f"{base}/oauth/authorize",
                data=urllib.parse.urlencode({
                    "client_id": "claude-web",
                    "redirect_uri": "https://claude.ai/api/mcp/auth_callback",
                    "token": "tok-claude-test",
                }).encode(),
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(no_pkce_post)
            self.assertEqual(ctx.exception.code, 400)
            ctx.exception.close()

            # 4i. Pre-auth oversized Content-Length rejected with 413 before reading body
            import http.client
            conn_http = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
            conn_http.putrequest("POST", "/oauth/token")
            conn_http.putheader("Content-Type", "application/x-www-form-urlencoded")
            conn_http.putheader("Content-Length", str(10 * 1024 * 1024))
            conn_http.endheaders()
            resp_413 = conn_http.getresponse()
            self.assertEqual(resp_413.status, 413)
            resp_413.read()
            conn_http.close()

            # 4j. claude.ai's sequence on one connection: a POST refused before its body is read
            # closes the connection, so the next request is not parsed from the leftover body (was 501)
            init = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}})
            conn_ka = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
            conn_ka.request("POST", "/s/old-token/mcp", init, {"Content-Type": "application/json"})
            resp_410 = conn_ka.getresponse()
            resp_410.read()
            self.assertEqual(resp_410.status, 410)
            self.assertEqual(resp_410.getheader("Connection"), "close")
            conn_ka.request("POST", "/mcp", init, {"Content-Type": "application/json", "Authorization": "Bearer tok-claude-test"})
            resp_ok = conn_ka.getresponse()
            resp_ok.read()
            self.assertEqual(resp_ok.status, 200)
            conn_ka.close()

            # 4j. Per-IP brute-force rate limiting returns 429 after MAX_AUTH_FAILURES_PER_WINDOW failed attempts
            self.srv._clear_auth_failures("127.0.0.1")
            for _ in range(self.srv.MAX_AUTH_FAILURES_PER_WINDOW):
                bad_tok_req = urllib.request.Request(
                    f"{base}/api/v1/briefing",
                    headers={"Authorization": "Bearer wrong-token-guess"},
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx:
                    urllib.request.urlopen(bad_tok_req)
                self.assertEqual(ctx.exception.code, 401)
                ctx.exception.close()
            rate_limited_req = urllib.request.Request(
                f"{base}/api/v1/briefing",
                headers={"Authorization": "Bearer tok-owner-test"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(rate_limited_req)
            self.assertEqual(ctx.exception.code, 429)
            ctx.exception.close()
            self.srv._clear_auth_failures("127.0.0.1")
        finally:
            httpd.shutdown()
            httpd.server_close()

    def test_public_deployment_defaults(self) -> None:
        # An Omni session counts as owner only for an email listed in MEMORY_ADMIN_EMAILS.
        sess = self.srv._mint_web_session(self.conn, "owner@example.com")
        self.assertEqual(self.srv.resolve_actor_from_token(sess, self.conn), "owner")
        os.environ["MEMORY_ADMIN_EMAILS"] = ""
        self.srv.MEMORY_ADMIN_EMAILS = set()
        self.assertIsNone(self.srv.resolve_actor_from_token(sess, self.conn))
        # CF-Connecting-IP is trusted only behind Cloudflare.
        hdrs = {"CF-Connecting-IP": "203.0.113.9"}
        self.assertEqual(self.srv._client_ip(hdrs, ("10.0.0.2", 1)), "10.0.0.2")
        os.environ["MEMORY_BEHIND_CLOUDFLARE"] = "1"
        try:
            self.assertEqual(self.srv._client_ip(hdrs, ("10.0.0.2", 1)), "203.0.113.9")
        finally:
            os.environ.pop("MEMORY_BEHIND_CLOUDFLARE")
        # Aliases can never route a path into personal/.
        self.srv.SCOPE_ALIASES["secret"] = "personal"
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.normalize_note_path("secret/x.md")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.normalize_scope("secret")

    def test_security_audit_run2_regressions(self) -> None:
        import io, time, zipfile
        srv = self.srv
        # PDF fallback stays linear on unterminated streams and backslash runs.
        start = time.monotonic()
        srv._extract_pdf_text_stdlib(b"%PDF-1.4\n" + b"stream\n" * 8000)
        srv._extract_pdf_text_stdlib(b"%PDF-1.4\nstream\nBT [" + b"\\" * 40 + b"\nendstream\n")
        self.assertLess(time.monotonic() - start, 1.0)
        # OAuth codes only go to allowed connector hosts or loopback.
        self.assertTrue(srv.validate_oauth_redirect_uri("https://claude.ai/api/mcp/auth_callback"))
        self.assertTrue(srv.validate_oauth_redirect_uri("http://127.0.0.1:9/cb"))
        with self.assertRaises(srv.MemoryError):
            srv.validate_oauth_redirect_uri("https://attacker.example.net/cb")
        # A UTF-16 DOCX cannot smuggle a DTD past the guard.
        xml = ('<?xml version="1.0" encoding="UTF-16"?><!DOCTYPE d [<!ENTITY e "AAAAAAAAAA">]>'
               '<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main">'
               "<w:body><w:p><w:r><w:t>&e;&e;</w:t></w:r></w:p></w:body></w:document>").encode("utf-16")
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w") as zf:
            zf.writestr("word/document.xml", xml)
        _, body = srv.extract_docx_markdown(Path("x.docx"), buf.getvalue())
        self.assertIn("DTD declarations are not permitted", body)
        # Owner-token browser sessions end when the owner token changes.
        sess = srv._mint_web_session(self.conn, srv.owner_session_email())
        self.assertEqual(srv.resolve_actor_from_token(sess, self.conn), "owner")
        os.environ["MEMORY_OWNER_TOKEN"] = "tok-owner-rotated"
        try:
            self.assertIsNone(srv.resolve_actor_from_token(sess, self.conn))
        finally:
            os.environ["MEMORY_OWNER_TOKEN"] = "tok-owner-test"
        # OAuth tokens live only as long as the credential that approved them.
        parent = "role:" + hashlib.sha256(b"tok-claude-test").hexdigest()
        self.assertTrue(srv.oauth_parent_valid(parent, "claude"))
        os.environ["MEMORY_CLAUDE_TOKEN"] = "tok-claude-rotated"
        try:
            self.assertFalse(srv.oauth_parent_valid(parent, "claude"))
        finally:
            os.environ["MEMORY_CLAUDE_TOKEN"] = "tok-claude-test"
        self.assertTrue(srv.oauth_parent_valid("email:owner@example.com", "claude"))
        self.assertFalse(srv.oauth_parent_valid("email:gone@example.com", "claude"))
        self.assertFalse(srv.oauth_parent_valid("", "owner"))
        # Vault reads never follow a symlink, even one swapped in after the directory walk.
        (self.vault_dir / "shared").mkdir(parents=True, exist_ok=True)
        os.symlink("/etc/hostname", self.vault_dir / "shared" / "link.md")
        with self.assertRaises(srv.MemoryPermissionError):
            srv.read_vault_file("shared/link.md")
        # Writes walk directories without following symlinks too.
        outside = self.root / "outside"
        outside.mkdir()
        os.symlink(outside, self.vault_dir / "shared" / "linkdir")
        with self.assertRaises(srv.MemoryPermissionError):
            srv._vault_dir_fd(["shared", "linkdir"], create=True)
        self.assertEqual(list(outside.iterdir()), [])

    def test_device_login_and_connected_apps(self) -> None:
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        threading.Thread(target=httpd.serve_forever, daemon=True).start()
        base = f"http://127.0.0.1:{port}"
        owner = {"Cookie": "__Host-vyn_memory_token=tok-owner-test", "Origin": base}

        def call(path: str, data: object = None, headers: dict[str, str] | None = None) -> tuple[int, str]:
            body = None if data is None else (
                urllib.parse.urlencode(data).encode() if "Cookie" in (headers or {}) else json.dumps(data).encode()
            )
            req = urllib.request.Request(f"{base}{path}", data=body, headers=headers or {})
            try:
                with urllib.request.urlopen(req) as resp:
                    return resp.status, resp.read().decode()
            except urllib.error.HTTPError as exc:
                with exc:
                    return exc.code, exc.read().decode()

        try:
            _, raw = call("/device/code", {"app": "Codex<script>", "user": "veera", "host": "laptop", "os": "Linux 6.8"})
            start = json.loads(raw)
            code, dev = start["user_code"], start["device_code"]
            self.assertEqual(call("/device/token", {"device_code": dev})[1], '{"error": "authorization_pending"}')
            # The approval page needs the owner, shows who is asking, and escapes what the device sent.
            self.assertEqual(call(f"/device?code={code}")[0], 401)
            status, page = call(f"/device?code={code}", headers=owner)
            self.assertEqual(status, 200)
            self.assertIn("Codexscript · veera@laptop · Linux 6.8", page)
            self.assertIn('<option value="chatgpt" selected>', page)
            csrf = page.split('name="csrf_token" value="')[1].split('"')[0]
            # No CSRF token, or another site's Origin: refused.
            self.assertEqual(call("/device", {"code": code, "role": "chatgpt", "decision": "approve"}, owner)[0], 403)
            self.assertEqual(call("/device", {"code": code, "role": "chatgpt", "decision": "approve", "csrf_token": csrf},
                                  {**owner, "Origin": "https://evil.example"})[0], 403)
            self.srv._clear_auth_failures("127.0.0.1")
            self.assertEqual(call("/device", {"code": code, "role": "chatgpt", "decision": "approve", "csrf_token": csrf}, owner)[0], 200)
            got = json.loads(call("/device/token", {"device_code": dev})[1])
            self.assertEqual(got["actor"], "chatgpt")
            tok = got["access_token"]
            self.assertEqual(call("/device/token", {"device_code": dev})[0], 400)  # one token per approval
            auth = {"Authorization": f"Bearer {tok}"}
            self.assertEqual(json.loads(call("/api/v1/briefing", headers=auth)[1])["authenticated_actor"], "chatgpt")
            # Connected apps lists the device and revokes it.
            apps = call("/apps", headers=owner)[1]
            self.assertIn("veera@laptop", apps)
            row_id = apps.split('name="kind" value="token"><input type="hidden" name="id" value="')[1].split('"')[0]
            csrf = apps.split('name="csrf_token" value="')[1].split('"')[0]

            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):
                    return None

            req = urllib.request.Request(f"{base}/apps", data=urllib.parse.urlencode(
                {"kind": "token", "id": row_id, "csrf_token": csrf}).encode(), headers=owner)
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.build_opener(NoRedirect).open(req)
            self.assertEqual(ctx.exception.code, 303)
            ctx.exception.close()
            self.assertEqual(call("/api/v1/briefing", headers=auth)[0], 401)
            # A denied request gets no token; /apps CSRF token cannot be reused on /device (purpose-scoped).
            start = json.loads(call("/device/code", {"app": "Claude Code"})[1])
            self.assertEqual(call("/device", {"code": start["user_code"], "role": "claude", "decision": "deny", "csrf_token": csrf}, owner)[0], 403)
            deny_page = call(f"/device?code={start['user_code']}", headers=owner)[1]
            device_csrf = deny_page.split('name="csrf_token" value="')[1].split('"')[0]
            call("/device", {"code": start["user_code"], "role": "claude", "decision": "deny", "csrf_token": device_csrf}, owner)
            self.assertEqual(json.loads(call("/device/token", {"device_code": start["device_code"]})[1])["error"], "access_denied")
        finally:
            self.srv._clear_auth_failures("127.0.0.1")
            httpd.shutdown()
            httpd.server_close()

    def test_omni_sso_login_oauth_session_and_refresh_token(self) -> None:
        os.environ["MEMORY_ADMIN_EMAILS"] = "owner@example.com"
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"

        class NoRedirect(urllib.request.HTTPRedirectHandler):
            def redirect_request(self, req, fp, code, msg, headers, newurl):
                return None

        no_redir = urllib.request.build_opener(NoRedirect)
        orig_exchange = self.srv.exchange_omni_handoff
        try:
            # 1. Start Omni SSO flow -> 303 redirect to omni.example.com/hub/signin?state=memory_...
            try:
                no_redir.open(f"{base}/auth/start?next=%2F%3Fscope%3Dcareer")
                self.fail("Expected 303 redirect from /auth/start")
            except urllib.error.HTTPError as e:
                self.assertEqual(e.code, 303)
                loc = e.headers.get("Location", "")
                set_cookie = e.headers.get("Set-Cookie", "")
                e.close()
            self.assertIn("/hub/signin?state=memory_", loc)
            state_val = urllib.parse.parse_qs(urllib.parse.urlsplit(loc).query)["state"][0]
            self.assertIn(state_val, set_cookie)

            # 2. Non-admin member returned by Omni is rejected with 403
            self.srv.exchange_omni_handoff = lambda code: {
                "email": "member@example.com",
                "is_admin": False,
                "active_access": True,
            }
            cb_nonadmin = urllib.request.Request(
                f"{base}/auth/callback?code=code-member&state={state_val}",
                headers={"Cookie": f"__Host-vyn_memory_state={state_val}"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                no_redir.open(cb_nonadmin)
            self.assertEqual(ctx.exception.code, 403)
            ctx.exception.close()

            # 3. Start again and complete callback as owner@example.com (is_admin=True)
            try:
                no_redir.open(f"{base}/auth/start?next=%2F%3Fscope%3Dcareer")
                self.fail("Expected 303 redirect from /auth/start")
            except urllib.error.HTTPError as e:
                loc2 = e.headers.get("Location", "")
                e.close()
            state2 = urllib.parse.parse_qs(urllib.parse.urlsplit(loc2).query)["state"][0]
            self.srv.exchange_omni_handoff = lambda code: {
                "email": "owner@example.com",
                "is_admin": True,
                "active_access": False,
            }
            cb_owner = urllib.request.Request(
                f"{base}/auth/callback?code=code-owner&state={state2}",
                headers={"Cookie": f"__Host-vyn_memory_state={state2}"},
            )
            try:
                no_redir.open(cb_owner)
                self.fail("Expected 303 redirect from /auth/callback")
            except urllib.error.HTTPError as e:
                self.assertEqual(e.code, 303)
                self.assertEqual(e.headers.get("Location"), "/?scope=career")
                cookies = e.headers.get_all("Set-Cookie") or []
                e.close()
            sess_cookie_hdr = next(c for c in cookies if "vyn_memory_token=vms_" in c)
            sess_tok = sess_cookie_hdr.split("vyn_memory_token=", 1)[1].split(";", 1)[0]
            self.assertTrue(sess_tok.startswith("vms_"))

            # 4. Owner session cookie grants access to GET / dashboard
            dash_req = urllib.request.Request(
                f"{base}/?scope=career",
                headers={"Cookie": f"__Host-vyn_memory_token={sess_tok}", "Accept": "text/html"},
            )
            with urllib.request.urlopen(dash_req) as resp:
                self.assertEqual(resp.status, 200)
                self.assertIn("Vyn Unified Obsidian Vault", resp.read().decode())

            # 5. One-click OAuth 2.1 approval using Omni session cookie (omni_session=1, role=chatgpt)
            import re as _re
            verifier = "omni-pkce-verifier-string-1234567890-abcdef"
            challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
            oauth_get = urllib.request.Request(
                f"{base}/oauth/authorize?response_type=code&client_id=chatgpt-web"
                f"&redirect_uri={urllib.parse.quote('https://chatgpt.com/connector_platform_oauth_redirect', safe='')}"
                f"&state=st99&code_challenge={challenge}&code_challenge_method=S256",
                headers={"Cookie": f"__Host-vyn_memory_token={sess_tok}"},
            )
            with urllib.request.urlopen(oauth_get) as resp:
                html_oauth = resp.read().decode()
                self.assertIn("Omni Owner Session", html_oauth)
                self.assertIn('value="chatgpt" selected', html_oauth)
            m_csrf = _re.search(r'name="csrf_token"\s+value="([^"]+)"', html_oauth)
            self.assertIsNotNone(m_csrf)
            oauth_csrf = m_csrf.group(1) if m_csrf else ""

            # 5a. OAuth omni_session=1 without csrf_token or from Sec-Fetch-Site: same-site is rejected with 401
            oauth_no_csrf = urllib.request.Request(
                f"{base}/oauth/authorize",
                data=urllib.parse.urlencode({
                    "client_id": "chatgpt-web",
                    "redirect_uri": "https://chatgpt.com/connector_platform_oauth_redirect",
                    "state": "st99",
                    "code_challenge": challenge,
                    "code_challenge_method": "S256",
                    "omni_session": "1",
                    "role": "chatgpt",
                }).encode(),
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Sec-Fetch-Site": "same-origin",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_nc:
                no_redir.open(oauth_no_csrf)
            self.assertEqual(ctx_nc.exception.code, 401)
            ctx_nc.exception.close()

            oauth_same_site = urllib.request.Request(
                f"{base}/oauth/authorize",
                data=urllib.parse.urlencode({
                    "client_id": "chatgpt-web",
                    "redirect_uri": "https://chatgpt.com/connector_platform_oauth_redirect",
                    "state": "st99",
                    "code_challenge": challenge,
                    "code_challenge_method": "S256",
                    "omni_session": "1",
                    "csrf_token": oauth_csrf,
                    "role": "chatgpt",
                }).encode(),
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Sec-Fetch-Site": "same-site",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_ss:
                no_redir.open(oauth_same_site)
            self.assertEqual(ctx_ss.exception.code, 401)
            ctx_ss.exception.close()

            self.srv._clear_auth_failures("127.0.0.1")
            oauth_post = urllib.request.Request(
                f"{base}/oauth/authorize",
                data=urllib.parse.urlencode({
                    "client_id": "chatgpt-web",
                    "redirect_uri": "https://chatgpt.com/connector_platform_oauth_redirect",
                    "state": "st99",
                    "code_challenge": challenge,
                    "code_challenge_method": "S256",
                    "omni_session": "1",
                    "csrf_token": oauth_csrf,
                    "role": "chatgpt",
                }).encode(),
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Sec-Fetch-Site": "same-origin",
                },
                method="POST",
            )
            try:
                no_redir.open(oauth_post)
                self.fail("Expected 302 redirect on OAuth approval")
            except urllib.error.HTTPError as e:
                self.assertEqual(e.code, 302)
                oauth_loc = e.headers.get("Location", "")
                e.close()
            oauth_qs = urllib.parse.parse_qs(urllib.parse.urlsplit(oauth_loc).query)
            oauth_code = oauth_qs["code"][0]
            self.assertEqual(oauth_qs["state"], ["st99"])
            self.assertEqual(oauth_qs["iss"], [self.srv.PUBLIC_URL])

            # 6. Exchange authorization_code -> access_token + refresh_token, then rotate via grant_type=refresh_token
            tok_req = urllib.request.Request(
                f"{base}/oauth/token",
                data=urllib.parse.urlencode({
                    "grant_type": "authorization_code",
                    "code": oauth_code,
                    "code_verifier": verifier,
                    "client_id": "chatgpt-web",
                    "redirect_uri": "https://chatgpt.com/connector_platform_oauth_redirect",
                }).encode(),
                method="POST",
            )
            with urllib.request.urlopen(tok_req) as resp:
                tok_res = json.loads(resp.read().decode())
            access_1 = tok_res["access_token"]
            refresh_1 = tok_res["refresh_token"]
            self.assertEqual(tok_res["scope"], "memory")
            self.assertEqual(self.srv.resolve_actor_from_token(access_1, self.conn), "chatgpt")

            refresh_req = urllib.request.Request(
                f"{base}/oauth/token",
                data=urllib.parse.urlencode({
                    "grant_type": "refresh_token",
                    "refresh_token": refresh_1,
                    "client_id": "chatgpt-web",
                }).encode(),
                method="POST",
            )
            with urllib.request.urlopen(refresh_req) as resp:
                ref_res = json.loads(resp.read().decode())
            access_2 = ref_res["access_token"]
            self.assertEqual(ref_res["scope"], "memory")
            self.assertNotEqual(access_1, access_2)
            self.assertIsNone(self.srv.resolve_actor_from_token(access_1, self.conn))
            self.assertEqual(self.srv.resolve_actor_from_token(access_2, self.conn), "chatgpt")

            # 6b. Revoking email from MEMORY_ADMIN_EMAILS immediately invalidates active web_sessions for that email
            os.environ["MEMORY_ADMIN_EMAILS"] = "other-admin@example.com"
            self.assertIsNone(self.srv.resolve_actor_from_token(sess_tok, self.conn))
            os.environ["MEMORY_ADMIN_EMAILS"] = "owner@example.com"
            self.assertEqual(self.srv.resolve_actor_from_token(sess_tok, self.conn), "owner")

            # 7. Cross-site or prefetch GET /logout is ignored (400) without revoking session; same-origin GET /logout revokes it
            cross_logout = urllib.request.Request(
                f"{base}/logout",
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Sec-Fetch-Site": "cross-site",
                },
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_cl:
                urllib.request.urlopen(cross_logout)
            self.assertEqual(ctx_cl.exception.code, 400)
            ctx_cl.exception.close()
            self.assertEqual(self.srv.resolve_actor_from_token(sess_tok, self.conn), "owner")

            logout_req = urllib.request.Request(
                f"{base}/logout",
                headers={"Cookie": f"__Host-vyn_memory_token={sess_tok}"},
            )
            with urllib.request.urlopen(logout_req) as resp:
                self.assertEqual(resp.status, 200)
            self.assertIsNone(self.srv.resolve_actor_from_token(sess_tok, self.conn))
        finally:
            self.srv.exchange_omni_handoff = orig_exchange
            httpd.shutdown()
            httpd.server_close()

    def test_pdf_and_docx_indexing_upload_and_download(self) -> None:
        import io
        import zipfile
        import zlib

        # 1. Build a valid .docx archive in memory (Heading1 + paragraph + table)
        docx_buf = io.BytesIO()
        doc_xml = (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main">'
            "<w:body>"
            '<w:p><w:pPr><w:pStyle w:val="Heading1"/></w:pPr><w:r><w:t>Sample Resume 2026</w:t></w:r></w:p>'
            "<w:p><w:r><w:t>Example engineer working on storage drivers.</w:t></w:r></w:p>"
            "<w:tbl>"
            "<w:tr><w:tc><w:p><w:r><w:t>Company</w:t></w:r></w:p></w:tc><w:tc><w:p><w:r><w:t>Domain</w:t></w:r></w:p></w:tc></w:tr>"
            "<w:tr><w:tc><w:p><w:r><w:t>Example Corp</w:t></w:r></w:p></w:tc><w:tc><w:p><w:r><w:t>BSP &amp; IOMMU</w:t></w:r></w:p></w:tc></w:tr>"
            "</w:tbl>"
            "</w:body></w:document>"
        )
        with zipfile.ZipFile(docx_buf, "w", zipfile.ZIP_DEFLATED) as zf:
            zf.writestr("word/document.xml", doc_xml)
        docx_bytes = docx_buf.getvalue()

        # 2. Build a valid .pdf with a FlateDecode content stream
        stream_raw = b"BT /F1 12 Tf 72 720 Td (Linux Kernel XylographyDMA77 Coherency Textbook) Tj ET"
        stream_compressed = zlib.compress(stream_raw)
        pdf_bytes = (
            b"%PDF-1.4\n"
            b"1 0 obj << /Type /Catalog /Pages 2 0 R >> endobj\n"
            b"2 0 obj << /Type /Pages /Kids [3 0 R] /Count 1 >> endobj\n"
            b"3 0 obj << /Type /Page /Parent 2 0 R /Contents 4 0 R >> endobj\n"
            b"4 0 obj << /Length " + str(len(stream_compressed)).encode() + b" /Filter /FlateDecode >>\nstream\n"
            + stream_compressed
            + b"\nendstream\nendobj\n%%EOF\n"
        )

        # Drop the PDF directly into vault/resources/books/ and verify auto-sync + scope isolation
        books_dir = self.vault_dir / "resources/books"
        books_dir.mkdir(parents=True, exist_ok=True)
        (books_dir / "linux-dma-book.pdf").write_bytes(pdf_bytes)

        career_search = self.srv.op_search(self.conn, query="XylographyDMA77", scope="career")
        self.assertEqual(len(career_search["notes"]), 0)

        books_search = self.srv.op_search(self.conn, query="XylographyDMA77", scope="resources/books")
        self.assertEqual(len(books_search["notes"]), 1)
        self.assertEqual(books_search["notes"][0]["path"], "resources/books/linux-dma-book.pdf")

        pdf_note = self.srv.op_read_note(self.conn, "resources/books/linux-dma-book.pdf")
        self.assertIn("Linux Kernel XylographyDMA77 Coherency Textbook", pdf_note["content"])

        # 3. Upload .docx via POST /api/v1/upload (Base64) and verify table + text extraction
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            up_req = urllib.request.Request(
                f"{base}/api/v1/upload",
                data=json.dumps({
                    "filename": "Sample-Resume-2026.docx",
                    "base64_content": base64.b64encode(docx_bytes).decode("ascii"),
                    "scope": "career",
                    "title": "Sample Resume 2026 (DOCX)",
                    "tags": ["resume", "docx"],
                }).encode("utf-8"),
                headers={
                    "Authorization": "Bearer tok-chatgpt-test",
                    "Content-Type": "application/json",
                },
                method="POST",
            )
            with urllib.request.urlopen(up_req) as resp:
                up_res = json.loads(resp.read().decode())
            self.assertEqual(up_res["status"], "uploaded")
            self.assertEqual(up_res["path"], "career/Sample-Resume-2026.docx")
            self.assertEqual(up_res["scope"], "career")

            docx_note = self.srv.op_read_note(self.conn, "career/Sample-Resume-2026.docx")
            self.assertIn("Example engineer working on storage drivers", docx_note["content"])
            self.assertIn("| Example Corp | BSP & IOMMU |", docx_note["content"])

            # 4. Browser multipart/form-data POST /upload and GET /download with owner session cookie + session-bound CSRF token
            sess_tok = self.srv._mint_web_session(self.conn, "owner@example.com")
            csrf_tok = self.srv._mint_upload_csrf(purpose="upload", session_token=sess_tok)
            boundary = "----VynTestBoundary987654"
            mp_body = (
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="csrf_token"\r\n\r\n'
                f"{csrf_tok}\r\n"
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="scope"\r\n\r\n'
                "career/embedded/linux\r\n"
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="title"\r\n\r\n'
                "Browser Uploaded PDF\r\n"
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="file"; filename="kernel-slides.pdf"\r\n'
                "Content-Type: application/pdf\r\n\r\n"
            ).encode("utf-8") + pdf_bytes + f"\r\n--{boundary}--\r\n".encode("utf-8")

            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):
                    return None

            no_redir = urllib.request.build_opener(NoRedirect)
            mp_req = urllib.request.Request(
                f"{base}/upload",
                data=mp_body,
                headers={
                    "Cookie": f"cf_clearance=weird[val]; vyn_memory_token=stale-old-token; __Host-vyn_memory_token={sess_tok}",
                    "Origin": "null",
                    "Sec-Fetch-Site": "same-origin",
                    "Content-Type": f"multipart/form-data; boundary={boundary}",
                },
                method="POST",
            )
            try:
                no_redir.open(mp_req)
                self.fail("Expected 303 redirect after browser upload")
            except urllib.error.HTTPError as e:
                loc_val = e.headers.get("Location", "")
                e.close()
                self.assertEqual(e.code, 303)
                self.assertIn("note=career/embedded/linux/kernel-slides.pdf", loc_val)

            # 4a. Cookie-authenticated POST /upload WITHOUT csrf_token is rejected with 403
            mp_no_csrf = (
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="scope"\r\n\r\n'
                "career/embedded/linux\r\n"
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="file"; filename="no-csrf.md"\r\n'
                "Content-Type: text/markdown\r\n\r\n"
                "# Missing CSRF\n"
                f"\r\n--{boundary}--\r\n"
            ).encode("utf-8")
            mp_no_csrf_req = urllib.request.Request(
                f"{base}/upload",
                data=mp_no_csrf,
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Sec-Fetch-Site": "same-origin",
                    "Content-Type": f"multipart/form-data; boundary={boundary}",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_nc2:
                no_redir.open(mp_no_csrf_req)
            self.assertEqual(ctx_nc2.exception.code, 403)
            ctx_nc2.exception.close()

            # 4b. Unauthenticated or logged-out POST /upload is rejected with 401 before reading body even if csrf_token is present
            mp_csrf_body = (
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="csrf_token"\r\n\r\n'
                f"{csrf_tok}\r\n"
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="scope"\r\n\r\n'
                "career/embedded/linux\r\n"
                f"--{boundary}\r\n"
                'Content-Disposition: form-data; name="file"; filename="csrf-uploaded.md"\r\n'
                "Content-Type: text/markdown\r\n\r\n"
                "# Uploaded without session cookie\n"
                f"\r\n--{boundary}--\r\n"
            ).encode("utf-8")
            mp_csrf_req = urllib.request.Request(
                f"{base}/upload",
                data=mp_csrf_body,
                headers={
                    "Origin": "null",
                    "Sec-Fetch-Site": "same-origin",
                    "Content-Type": f"multipart/form-data; boundary={boundary}",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                no_redir.open(mp_csrf_req)
            self.assertEqual(ctx.exception.code, 401)
            ctx.exception.close()

            # 4c. Cross-origin or spoofed X-Forwarded-Host POST /upload is rejected with 401 even if session cookie is present
            cross_req = urllib.request.Request(
                f"{base}/upload",
                data=mp_body,
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Origin": "https://evil.example.com",
                    "X-Forwarded-Host": "evil.example.com",
                    "Content-Type": f"multipart/form-data; boundary={boundary}",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                no_redir.open(cross_req)
            self.assertEqual(ctx.exception.code, 401)
            ctx.exception.close()
            self.srv._clear_auth_failures("127.0.0.1")

            # 4d. Verify GET /download returns the exact original PDF bytes + sandbox CSP & X-Frame-Options for owner
            dl_req = urllib.request.Request(
                f"{base}/download?path=career/embedded/linux/kernel-slides.pdf",
                headers={"Cookie": f"__Host-vyn_memory_token={sess_tok}"},
            )
            with urllib.request.urlopen(dl_req) as resp:
                self.assertEqual(resp.status, 200)
                self.assertEqual(resp.headers.get("Content-Type"), "application/pdf")
                self.assertEqual(resp.headers.get("Content-Security-Policy"), "default-src 'none'; sandbox")
                self.assertEqual(resp.headers.get("X-Frame-Options"), "DENY")
                self.assertEqual(resp.read(), pdf_bytes)

            # Verify SQL LIKE wildcard in op_read_note does not enumerate vault paths
            with self.assertRaises(self.srv.MemoryError) as ctx_wild:
                self.srv.op_read_note(self.conn, "%.md")
            self.assertIn("not found", str(ctx_wild.exception))
            self.assertNotIn("Ambiguous note name", str(ctx_wild.exception))

            # 4e. Spoofed PDF/DOCX without magic bytes are rejected, and _extract_pdf_text_stdlib bounds decompression
            with self.assertRaises(self.srv.MemoryError):
                self.srv.op_upload_document(
                    self.conn,
                    "chatgpt",
                    filename="spoofed.pdf",
                    raw_bytes=b"<html><script>alert(1)</script></html>",
                    scope="career",
                )
            with self.assertRaises(self.srv.MemoryError):
                self.srv.op_upload_document(
                    self.conn,
                    "chatgpt",
                    filename="spoofed.docx",
                    raw_bytes=b"not-a-zip-archive",
                    scope="career",
                )
            big_stream = zlib.compress(b"BT (" + (b"A" * (6 * 1024 * 1024)) + b") Tj ET", level=9)
            bounded_out = self.srv._extract_pdf_text_stdlib(
                b"%PDF-1.4\n1 0 obj\n<<>>\nstream\n" + big_stream + b"\nendstream\nendobj\n%%EOF",
                max_chars=50_000,
            )
            self.assertLessEqual(len(bounded_out), 50_000)

            # 4f. Unscoped op_search excludes resources/books, while explicit scope="resources/books" includes it, and agents can upload to resources/books
            unscoped_book_hit = self.srv.op_search(self.conn, query="XylographyDMA77", scope="")
            unscoped_paths = [n["path"] for n in unscoped_book_hit["notes"]]
            self.assertNotIn("resources/books/linux-dma-book.pdf", unscoped_paths)
            scoped_book_hit = self.srv.op_search(self.conn, query="XylographyDMA77", scope="resources/books")
            self.assertEqual(len(scoped_book_hit["notes"]), 1)
            self.assertEqual(scoped_book_hit["notes"][0]["path"], "resources/books/linux-dma-book.pdf")
            agent_book_up = self.srv.op_upload_document(
                self.conn,
                "chatgpt",
                filename="agent-book.pdf",
                raw_bytes=pdf_bytes,
                scope="resources/books",
            )
            self.assertEqual(agent_book_up["scope"], "resources/books")

            # Verify non-owner token is rejected with 403 on GET /download
            dl_agent = urllib.request.Request(
                f"{base}/download?path=career/embedded/linux/kernel-slides.pdf",
                headers={"Authorization": "Bearer tok-claude-test"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                urllib.request.urlopen(dl_agent)
            self.assertEqual(ctx.exception.code, 403)
            ctx.exception.close()

            # 4g. POST /messages requires authentication (401) and matching SSE session actor (403)
            import queue as _queue
            with self.srv.SSE_LOCK:
                self.srv.SSE_SESSIONS["test-sse-1"] = ("claude", _queue.Queue(maxsize=8))
            try:
                unauth_msg = urllib.request.Request(
                    f"{base}/messages?session_id=test-sse-1",
                    data=b'{"jsonrpc":"2.0","id":1,"method":"ping"}',
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx_um:
                    urllib.request.urlopen(unauth_msg)
                self.assertEqual(ctx_um.exception.code, 401)
                ctx_um.exception.close()
                self.srv._clear_auth_failures("127.0.0.1")

                mismatch_msg = urllib.request.Request(
                    f"{base}/messages?session_id=test-sse-1",
                    data=b'{"jsonrpc":"2.0","id":1,"method":"ping"}',
                    headers={
                        "Authorization": "Bearer tok-chatgpt-test",
                        "Content-Type": "application/json",
                    },
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx_mm:
                    urllib.request.urlopen(mismatch_msg)
                self.assertEqual(ctx_mm.exception.code, 403)
                ctx_mm.exception.close()

                ok_msg = urllib.request.Request(
                    f"{base}/messages?session_id=test-sse-1",
                    data=b'{"jsonrpc":"2.0","id":1,"method":"ping"}',
                    headers={
                        "Authorization": "Bearer tok-claude-test",
                        "Content-Type": "application/json",
                    },
                    method="POST",
                )
                with urllib.request.urlopen(ok_msg) as resp_om:
                    self.assertEqual(resp_om.status, 202)
            finally:
                with self.srv.SSE_LOCK:
                    self.srv.SSE_SESSIONS.pop("test-sse-1", None)

            # 4h. Backslash open-redirect next=/\evil.example.com sanitized to /?scope=career, Transfer-Encoding rejected with 411, and non-int depth rejected with 400
            self.assertEqual(self.srv._sanitize_next_path("/\\evil.example.com"), "/?scope=career")
            self.assertEqual(self.srv._sanitize_next_path("//evil.example.com"), "/?scope=career")
            self.assertEqual(self.srv._sanitize_next_path("/?scope=career&note=test.md"), "/?scope=career&note=test.md")

            import http.client as _hc
            conn_te = _hc.HTTPConnection("127.0.0.1", port, timeout=5)
            conn_te.putrequest("POST", "/oauth/register")
            conn_te.putheader("Transfer-Encoding", "chunked")
            conn_te.endheaders()
            resp_411 = conn_te.getresponse()
            self.assertEqual(resp_411.status, 411)
            resp_411.read()
            conn_te.close()

            bad_depth_req = urllib.request.Request(
                f"{base}/api/v1/context?target=career/00-Read-Before-Interview.md&depth=not-an-int",
                headers={"Authorization": "Bearer tok-claude-test"},
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_bd:
                urllib.request.urlopen(bad_depth_req)
            self.assertEqual(ctx_bd.exception.code, 400)
            ctx_bd.exception.close()
        finally:
            httpd.shutdown()
            httpd.server_close()

    def test_security_audit_run3_regressions(self) -> None:
        # 1. render_markdown_html never injects <em>/<strong>/<del>/<code> inside <a href="..."> attributes
        rendered = self.srv.render_markdown_html(
            "[a](https://example.com/*x) and [b](https://example.com/*y)\n[c](https://example.com/`code`)"
        )
        self.assertIn('href="https://example.com/*x"', rendered)
        self.assertIn('href="https://example.com/*y"', rendered)
        self.assertIn('href="https://example.com/code"', rendered)
        self.assertNotIn("href=\"https://example.com/<em>", rendered)
        self.assertNotIn("href=\"https://example.com/<code>", rendered)

        # 2. extract_pdf_markdown pypdf branch slices single-page text to max_chars
        import types
        fake_pypdf = types.ModuleType("pypdf")
        class _FakePage:
            def extract_text(self):
                return "A" * 600_000
        class _FakeReader:
            def __init__(self, _stream):
                self.metadata = None
                self.pages = [_FakePage()]
        fake_pypdf.PdfReader = _FakeReader
        old_pypdf = sys.modules.get("pypdf")
        sys.modules["pypdf"] = fake_pypdf
        try:
            _, body_md = self.srv.extract_pdf_markdown(Path("huge.pdf"), b"%PDF-1.4\n%%EOF", max_chars=50_000)
            self.assertLessEqual(len(body_md), 51_000)
            self.assertIn("Indexed first 1 of 1 pages (50,000 chars)", body_md)
        finally:
            if old_pypdf is None:
                sys.modules.pop("pypdf", None)
            else:
                sys.modules["pypdf"] = old_pypdf

        # 3. HTTP GET error handling (403/400 instead of RemoteDisconnected), MCP batch limit (<=32), and /device deny slot release
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        threading.Thread(target=httpd.serve_forever, daemon=True).start()
        base = f"http://127.0.0.1:{port}"
        try:
            for p_403 in ("/api/v1/search?scope=personal", "/api/v1/notes?scope=personal", "/api/v1/briefing?scope=personal"):
                req_403 = urllib.request.Request(f"{base}{p_403}", headers={"Authorization": "Bearer tok-claude-test"})
                with self.assertRaises(urllib.error.HTTPError) as ctx_403:
                    urllib.request.urlopen(req_403)
                self.assertEqual(ctx_403.exception.code, 403)
                ctx_403.exception.close()

            req_400 = urllib.request.Request(f"{base}/api/v1/notes?scope=agents/invalid", headers={"Authorization": "Bearer tok-claude-test"})
            with self.assertRaises(urllib.error.HTTPError) as ctx_400:
                urllib.request.urlopen(req_400)
            self.assertEqual(ctx_400.exception.code, 400)
            ctx_400.exception.close()

            # Oversized JSON-RPC batch (>32) is rejected with 400
            big_batch = json.dumps([{"jsonrpc": "2.0", "id": i, "method": "ping"} for i in range(33)]).encode()
            req_batch = urllib.request.Request(
                f"{base}/mcp",
                data=big_batch,
                headers={"Authorization": "Bearer tok-claude-test", "Content-Type": "application/json"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_b:
                urllib.request.urlopen(req_batch)
            self.assertEqual(ctx_b.exception.code, 400)
            ctx_b.exception.close()

            # Per-IP pending device_code cap prevents a single IP from exhausting global slots,
            # and denying a pending device_code immediately frees its pending slot
            codes = []
            for i in range(self.srv.MAX_PENDING_DEVICE_CODES_PER_IP):
                r_dc = urllib.request.Request(
                    f"{base}/device/code",
                    data=json.dumps({"app": "Codex", "host": f"h{i}"}).encode(),
                    headers={"Content-Type": "application/json"},
                    method="POST",
                )
                with urllib.request.urlopen(r_dc) as resp:
                    codes.append(json.loads(resp.read().decode()))
            # Next request from the same IP is throttled with 429
            r_dc_over = urllib.request.Request(
                f"{base}/device/code",
                data=b'{"app":"Codex"}',
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_over:
                urllib.request.urlopen(r_dc_over)
            self.assertEqual(ctx_over.exception.code, 429)
            ctx_over.exception.close()

            sess = self.srv._mint_web_session(self.conn, self.srv.owner_session_email())
            csrf = self.srv._mint_upload_csrf(purpose="device", session_token=sess)
            deny_req = urllib.request.Request(
                f"{base}/device",
                data=urllib.parse.urlencode({"code": codes[0]["user_code"], "csrf_token": csrf, "role": "chatgpt", "decision": "deny"}).encode(),
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess}",
                    "Sec-Fetch-Site": "same-origin",
                    "Content-Type": "application/x-www-form-urlencoded",
                },
                method="POST",
            )
            with urllib.request.urlopen(deny_req) as resp:
                self.assertEqual(resp.status, 200)
            r_dc_freed = urllib.request.Request(
                f"{base}/device/code",
                data=b'{"app":"Codex"}',
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(r_dc_freed) as resp_freed:
                self.assertEqual(resp_freed.status, 200)
        finally:
            self.srv._clear_auth_failures("127.0.0.1")
            httpd.shutdown()
            httpd.server_close()

    def test_fact_checking_and_web_fact_management(self) -> None:
        # 1. op_remember_fact flags potential_conflicts for other active facts in the same scope
        f1 = self.srv.op_remember_fact(
            self.conn,
            "claude",
            fact="Production deploys use blue-green cutover on Tuesdays.",
            scope="shared",
            subject="deploy-cadence",
            category="decision",
        )
        self.assertEqual(f1["potential_conflicts"], [])

        f2 = self.srv.op_remember_fact(
            self.conn,
            "chatgpt",
            fact="Production deploys happen on Fridays after QA freeze.",
            scope="shared",
            subject="release-window",
            category="decision",
        )
        self.assertTrue(any(c["id"] == f1["fact"]["id"] for c in f2["potential_conflicts"]))

        # Superseding deploy-cadence moves f1 into history
        f3 = self.srv.op_remember_fact(
            self.conn,
            "claude",
            fact="Production deploys use rolling updates on Wednesdays.",
            scope="shared",
            subject="deploy-cadence",
            category="decision",
        )
        self.assertIn(f1["fact"]["id"], f3["superseded_ids"])

        # 2. op_check_facts returns active matches, retired history, related notes, and guidance
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="shared/deploy-runbook.md",
            content="# Deploy Runbook\n\nProduction deploys run via rolling updates on Wednesdays.\n",
            scope="shared",
        )
        chk = self.srv.op_check_facts(self.conn, statement="Production deploys on Tuesdays", scope="shared", subject="deploy-cadence")
        self.assertTrue(any(f["id"] == f3["fact"]["id"] for f in chk["matching_active_facts"]))
        self.assertTrue(any(f["id"] == f1["fact"]["id"] for f in chk["matching_history_facts"]))
        self.assertTrue(any(n["path"] == "shared/deploy-runbook.md" for n in chk["related_notes"]))
        self.assertIn("active fact(s)", chk["guidance"])

        # 3. MCP memory_check_facts tool + REST /api/v1/fact-check + OpenAPI + Web UI POST /facts + /device lookup
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            # OpenAPI includes /api/v1/fact-check
            with urllib.request.urlopen(f"{base}/openapi.json") as resp:
                oa = json.loads(resp.read().decode())
            self.assertIn("/api/v1/fact-check", oa["paths"])

            # REST GET /api/v1/fact-check
            fc_req = urllib.request.Request(
                f"{base}/api/v1/fact-check?statement=Production+deploys&scope=shared",
                headers={"Authorization": "Bearer tok-claude-test"},
            )
            with urllib.request.urlopen(fc_req) as resp:
                fc_data = json.loads(resp.read().decode())
            self.assertGreaterEqual(len(fc_data["matching_active_facts"]), 1)

            # MCP tools/call memory_check_facts
            mcp_req = urllib.request.Request(
                f"{base}/mcp",
                data=json.dumps({
                    "jsonrpc": "2.0",
                    "id": 91,
                    "method": "tools/call",
                    "params": {
                        "name": "memory_check_facts",
                        "arguments": {"statement": "Production deploys", "scope": "shared", "subject": "deploy-cadence"},
                    },
                }).encode("utf-8"),
                headers={"Authorization": "Bearer tok-claude-test", "Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(mcp_req) as resp:
                mcp_res = json.loads(resp.read().decode())
            self.assertFalse(mcp_res["result"]["isError"])
            tool_payload = json.loads(mcp_res["result"]["content"][0]["text"])
            self.assertTrue(any(f["id"] == f3["fact"]["id"] for f in tool_payload["matching_active_facts"]))

            # Owner Web UI: GET /device without ?code= renders lookup form (200) instead of 404
            sess_tok = self.srv._mint_web_session(self.conn, self.srv.owner_session_email())
            owner_hdrs = {"Cookie": f"__Host-vyn_memory_token={sess_tok}", "Sec-Fetch-Site": "same-origin"}
            with urllib.request.urlopen(urllib.request.Request(f"{base}/device", headers=owner_hdrs)) as resp:
                self.assertEqual(resp.status, 200)
                dev_lookup = resp.read().decode()
            self.assertIn('name="code"', dev_lookup)

            # GET /apps shows connect guide
            with urllib.request.urlopen(urllib.request.Request(f"{base}/apps", headers=owner_hdrs)) as resp:
                apps_html = resp.read().decode()
            self.assertIn("memory.py login", apps_html)
            self.assertIn("/mcp", apps_html)

            # Owner Web UI POST /facts (add + retire) with session-bound purpose="facts" CSRF
            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):
                    return None

            no_redir = urllib.request.build_opener(NoRedirect)
            bad_csrf = self.srv._mint_upload_csrf(purpose="upload", session_token=sess_tok)
            bad_fact_req = urllib.request.Request(
                f"{base}/facts",
                data=urllib.parse.urlencode({
                    "csrf_token": bad_csrf,
                    "action": "add",
                    "scope": "shared",
                    "subject": "ui-fact",
                    "fact": "Should be rejected due to wrong CSRF purpose.",
                }).encode("utf-8"),
                headers={**owner_hdrs, "Content-Type": "application/x-www-form-urlencoded"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_bad:
                no_redir.open(bad_fact_req)
            self.assertEqual(ctx_bad.exception.code, 403)
            ctx_bad.exception.close()

            facts_csrf = self.srv._mint_upload_csrf(purpose="facts", session_token=sess_tok)
            add_fact_req = urllib.request.Request(
                f"{base}/facts",
                data=urllib.parse.urlencode({
                    "csrf_token": facts_csrf,
                    "action": "add",
                    "scope": "shared",
                    "subject": "ui-fact",
                    "category": "decision",
                    "fact": "Added directly from owner web UI.",
                    "next": "/?scope=shared",
                }).encode("utf-8"),
                headers={**owner_hdrs, "Content-Type": "application/x-www-form-urlencoded"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_add:
                no_redir.open(add_fact_req)
            self.assertEqual(ctx_add.exception.code, 303)
            ctx_add.exception.close()

            found_ui = self.srv.op_check_facts(self.conn, subject="ui-fact", scope="shared")
            self.assertEqual(len(found_ui["matching_active_facts"]), 1)
            ui_fact_id = found_ui["matching_active_facts"][0]["id"]

            retire_req = urllib.request.Request(
                f"{base}/facts",
                data=urllib.parse.urlencode({
                    "csrf_token": facts_csrf,
                    "action": "forget",
                    "fact_id": str(ui_fact_id),
                    "reason": "Superseded during review",
                    "next": "/?scope=shared",
                }).encode("utf-8"),
                headers={**owner_hdrs, "Content-Type": "application/x-www-form-urlencoded"},
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_ret:
                no_redir.open(retire_req)
            self.assertEqual(ctx_ret.exception.code, 303)
            ctx_ret.exception.close()

            after_retire = self.srv.op_check_facts(self.conn, subject="ui-fact", scope="shared")
            self.assertEqual(after_retire["matching_active_facts"], [])
            self.assertEqual(len(after_retire["matching_history_facts"]), 1)
            self.assertEqual(after_retire["matching_history_facts"][0]["invalidated_reason"], "Superseded during review")
        finally:
            self.srv._clear_auth_failures("127.0.0.1")
            httpd.shutdown()
            httpd.server_close()

    def test_security_hardening_followup(self) -> None:
        # 1. CSRF tokens reject cross-purpose, cross-session, and future timestamps
        tok_a = self.srv._mint_upload_csrf(purpose="upload", session_token="sess-A")
        self.assertTrue(self.srv._verify_upload_csrf(tok_a, purpose="upload", session_token="sess-A"))
        self.assertFalse(self.srv._verify_upload_csrf(tok_a, purpose="device", session_token="sess-A"))
        self.assertFalse(self.srv._verify_upload_csrf(tok_a, purpose="upload", session_token="sess-B"))
        future_tok = self.srv._mint_upload_csrf(now_ts=time.time() + 3600, purpose="upload", session_token="sess-A")
        self.assertFalse(self.srv._verify_upload_csrf(future_tok, purpose="upload", session_token="sess-A"))

        # 2. normalize_scope is idempotent and owner can write daily/inbox
        for raw in ("shared", "projects/alpha", "career", "career/embedded/linux", "agents/claude", "daily", "inbox"):
            once = self.srv.normalize_scope(raw)
            self.assertEqual(self.srv.normalize_scope(once), once)
        self.assertIn("daily", self.srv.writable_scopes_for("owner"))
        self.assertIn("inbox", self.srv.writable_scopes_for("owner"))

        # 3. Cross-agent writes are denied, and explicit_scope cannot place a note in a nested child scope denied to the actor
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.op_write_note(
                self.conn,
                "claude",
                path="agents/chatgpt/sneaky.md",
                content="# Sneaky\n",
            )
        orig_extra = self.srv.HERMES_EXTRA_WRITE
        try:
            self.srv.HERMES_EXTRA_WRITE = (*orig_extra, "business")
            with self.assertRaises(self.srv.MemoryPermissionError):
                self.srv.op_write_note(
                    self.conn,
                    "hermes",
                    path="secret/file.md",
                    content="# Secret\n",
                    scope="business",
                )
        finally:
            self.srv.HERMES_EXTRA_WRITE = orig_extra

        # 4. DOCX ZIP entry count cap rejects oversized central directories
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w") as zf:
            zf.writestr("word/document.xml", "<w:document xmlns:w='http://schemas.openxmlformats.org/wordprocessingml/2006/main'><w:body><w:p><w:r><w:t>ok</w:t></w:r></w:p></w:body></w:document>")
            for i in range(6):
                zf.writestr(f"extra/{i}.txt", "x")
        orig_cap = self.srv.MAX_DOCX_ZIP_ENTRIES
        try:
            self.srv.MAX_DOCX_ZIP_ENTRIES = 5
            with self.assertRaises(self.srv.MemoryError):
                self.srv.op_upload_document(self.conn, "claude", filename="many.docx", raw_bytes=buf.getvalue(), scope="shared")
        finally:
            self.srv.MAX_DOCX_ZIP_ENTRIES = orig_cap

        # 5. render_login_page adapts when OMNI_PUBLIC_URL is unset, and /auth/start does not pollute web_auth_states
        old_omni_env = os.environ.pop("OMNI_PUBLIC_URL", None)
        old_omni_mod = self.srv.OMNI_PUBLIC_URL
        try:
            self.srv.OMNI_PUBLIC_URL = ""
            login_no_omni = self.srv.render_login_page()
            self.assertNotIn("Sign in with Omni", login_no_omni)
            self.assertIn('id="owner-token"', login_no_omni)

            httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
            httpd.db = self.conn  # type: ignore[attr-defined]
            port = httpd.server_address[1]
            thread = threading.Thread(target=httpd.serve_forever, daemon=True)
            thread.start()
            base = f"http://127.0.0.1:{port}"
            try:
                before_states = self.conn.execute("SELECT COUNT(*) FROM web_auth_states").fetchone()[0]
                with self.assertRaises(urllib.error.HTTPError) as ctx_s:
                    urllib.request.urlopen(f"{base}/auth/start")
                self.assertEqual(ctx_s.exception.code, 404)
                ctx_s.exception.close()
                after_states = self.conn.execute("SELECT COUNT(*) FROM web_auth_states").fetchone()[0]
                self.assertEqual(before_states, after_states)

                # Origin: null without Sec-Fetch-Site is rejected on cookie-authenticated POST /upload
                sess = self.srv._mint_web_session(self.conn, self.srv.owner_session_email())
                csrf = self.srv._mint_upload_csrf(purpose="upload", session_token=sess)
                bnd = "----NullOriginTest"
                body = (
                    f"--{bnd}\r\nContent-Disposition: form-data; name=\"csrf_token\"\r\n\r\n{csrf}\r\n"
                    f"--{bnd}\r\nContent-Disposition: form-data; name=\"file\"; filename=\"a.md\"\r\n\r\n# Hi\r\n--{bnd}--\r\n"
                ).encode()
                req_null = urllib.request.Request(
                    f"{base}/upload",
                    data=body,
                    headers={
                        "Cookie": f"__Host-vyn_memory_token={sess}",
                        "Origin": "null",
                        "Content-Type": f"multipart/form-data; boundary={bnd}",
                    },
                    method="POST",
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx_null:
                    urllib.request.urlopen(req_null)
                self.assertEqual(ctx_null.exception.code, 401)
                self.assertIsNone(ctx_null.exception.headers.get("Access-Control-Allow-Origin"))
                ctx_null.exception.close()
            finally:
                self.srv._clear_auth_failures("127.0.0.1")
                httpd.shutdown()
                httpd.server_close()
        finally:
            self.srv.OMNI_PUBLIC_URL = old_omni_mod
            if old_omni_env is not None:
                os.environ["OMNI_PUBLIC_URL"] = old_omni_env

        # 6. CLI memory.py rejects remote http:// URLs while allowing https:// and loopback http://
        cli_spec = importlib.util.spec_from_file_location(
            "vyn_memory_cli_test",
            Path(__file__).resolve().parent / "skills" / "vyn-memory" / "memory.py",
        )
        assert cli_spec and cli_spec.loader
        cli_mod = importlib.util.module_from_spec(cli_spec)
        cli_spec.loader.exec_module(cli_mod)
        self.assertEqual(cli_mod._validate_hub_url("https://memory.example.com/"), "https://memory.example.com")
        self.assertEqual(cli_mod._validate_hub_url("http://127.0.0.1:8770"), "http://127.0.0.1:8770")
        self.assertEqual(cli_mod._validate_hub_url("http://vyn-memory:8770"), "http://vyn-memory:8770")
        with self.assertRaises(ValueError):
            cli_mod._validate_hub_url("http://memory.example.com")

    def test_web_ui_search_topics_and_traversal(self) -> None:
        # 1. Humanized README title uses parent folder name
        self.assertEqual(self.srv._humanize_note_title("README", "agents/decisions/README.md"), "Decisions — Overview")
        self.assertEqual(self.srv._humanize_note_title("", "career/embedded/c/README.md"), "C — Overview")

        # 2. Populate sibling notes in one topic + a verified fact
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="projects/alpha/00-overview.md",
            content="# Alpha Overview\n\nDMA ring buffer design for Alpha.\n",
            scope="projects/alpha",
        )
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="projects/alpha/01-ring-buffer.md",
            content="# Ring Buffer Deep Dive\n\nCache coherency and DMA descriptors.\n",
            scope="projects/alpha",
        )
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="projects/alpha/02-testing.md",
            content="# Testing Plan\n\nHardware loopback tests.\n",
            scope="projects/alpha",
        )
        self.srv.op_remember_fact(
            self.conn,
            "claude",
            fact="Alpha uses 64-byte aligned DMA descriptors.",
            scope="projects/alpha",
            subject="dma-align",
            category="decision",
        )

        # 3. Search view renders highlighted <mark> snippets, matching facts, and scope chips
        search_html = self.srv.render_dashboard_page(self.conn, "owner", search_query="DMA", session_token="s1")
        self.assertIn("Matching Verified Facts", search_html)
        self.assertIn("Matching Pages", search_html)
        self.assertIn("<mark>DMA</mark>", search_html)
        self.assertIn("filter-chip", search_html)

        # Opening a search hit preserves back-to-results link
        hit_html = self.srv.render_dashboard_page(
            self.conn,
            "owner",
            selected_note="projects/alpha/01-ring-buffer.md",
            search_query="DMA",
            session_token="s1",
        )
        self.assertIn("← Back to", hit_html)

        # 4. Topic Explorer view renders Recently Updated + Browse by Topic cards
        topics_html = self.srv.render_dashboard_page(self.conn, "owner", view="topics", session_token="s1")
        self.assertIn("Recently Updated", topics_html)
        self.assertIn("Browse by Topic", topics_html)
        self.assertIn("topic-card", topics_html)

        # 5. Reader renders Previous / Next page traversal bar & reading time
        mid_html = self.srv.render_dashboard_page(
            self.conn,
            "owner",
            selected_note="projects/alpha/01-ring-buffer.md",
            scope_filter="projects",
            session_token="s1",
        )
        self.assertIn("pager-nav", mid_html)
        self.assertIn("← Previous", mid_html)
        self.assertIn("Next →", mid_html)
        self.assertIn("min read", mid_html)

        # 6. Upstream 30-second self-starter files exist and match server.py contract
        repo_root = Path(__file__).resolve().parent
        compose_text = (repo_root / "docker-compose.yml").read_text(encoding="utf-8")
        env_ex_text = (repo_root / ".env.example").read_text(encoding="utf-8")
        self.assertIn("/app/server.py", compose_text)
        self.assertIn("/health", compose_text)
        self.assertIn("MEMORY_OWNER_TOKEN=", env_ex_text)

    def test_web_ui_archival_polish_and_theme_cookie(self) -> None:
        # 1. Emoji stripping & Markdown title cleanup
        self.assertEqual(self.srv._strip_leading_emoji("💼 Career"), "Career")
        self.assertEqual(self.srv._strip_leading_emoji("📄 Notes"), "Notes")
        self.assertEqual(
            self.srv._humanize_note_title("Mind Alchemy (`₹4,999`) **Guide**", "business/mind.md"),
            "Mind Alchemy (₹4,999) Guide",
        )

        # 2. op_search returns exact pre-LIMIT notes_total
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="projects/beta/01-dma.md",
            content="# Beta DMA\n\nDMA controller notes.\n",
            scope="projects/beta",
        )
        self.srv.op_remember_fact(
            self.conn,
            "claude",
            fact="Beta uses scatter-gather DMA.",
            scope="projects/beta",
            subject="beta-dma",
            category="fact",
        )
        res = self.srv.op_search(self.conn, query="DMA", limit=1)
        self.assertGreaterEqual(res["notes_total"], 1)
        self.assertLessEqual(len(res["notes"]), 1)

        # 3. Search view uses flat canvas (no nested card) & mobile-only collapsible facts in center
        search_html = self.srv.render_dashboard_page(
            self.conn, "owner", scope_filter="", search_query="DMA", session_token="s1", theme="dark"
        )
        self.assertIn('data-theme="dark"', search_html)
        self.assertIn('class="reader reader-flat"', search_html)
        self.assertIn('class="mobile-search-facts"', search_html)
        self.assertIn('class="skip-link"', search_html)

        # 4. Live HTTP: POST /theme persists vyn_theme cookie across GET / and GET /apps (with Current session + <h1>)
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            sess_tok = self.srv._mint_web_session(self.conn, "owner@example.com")

            class NoRedirect(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):
                    return None

            no_redir = urllib.request.build_opener(NoRedirect)
            req_theme = urllib.request.Request(
                f"{base}/theme",
                data=urllib.parse.urlencode({"theme": "dark", "next": "/apps"}).encode("utf-8"),
                headers={
                    "Content-Type": "application/x-www-form-urlencoded",
                    "Origin": base,
                    "Sec-Fetch-Site": "same-origin",
                },
                method="POST",
            )
            try:
                no_redir.open(req_theme)
                self.fail("Expected 303 redirect from POST /theme")
            except urllib.error.HTTPError as exc:
                self.assertEqual(exc.code, 303)
                self.assertEqual(exc.headers.get("Location"), "/apps")
                set_cookie = exc.headers.get("Set-Cookie") or ""
                self.assertIn("vyn_theme=dark", set_cookie)
                exc.close()

            # Cross-origin POST /theme is rejected with 403
            req_xorigin = urllib.request.Request(
                f"{base}/theme",
                data=b"theme=dark&next=/",
                headers={
                    "Content-Type": "application/x-www-form-urlencoded",
                    "Origin": "https://evil.example",
                    "Sec-Fetch-Site": "cross-site",
                },
                method="POST",
            )
            with self.assertRaises(urllib.error.HTTPError) as ctx_xo:
                no_redir.open(req_xorigin)
            self.assertEqual(ctx_xo.exception.code, 403)
            ctx_xo.exception.close()

            # GET /apps with vyn_theme=dark renders data-theme="dark", <h1>Connected apps</h1>, Current session badge, and two-step confirm
            req_apps = urllib.request.Request(
                f"{base}/apps",
                headers={"Cookie": f"__Host-vyn_memory_token={sess_tok}; vyn_theme=dark"},
            )
            with urllib.request.urlopen(req_apps) as resp:
                apps_html = resp.read().decode("utf-8")
            self.assertIn('data-theme="dark"', apps_html)
            self.assertIn("<h1>Connected apps</h1>", apps_html)
            self.assertIn("Current session", apps_html)
            self.assertIn("Confirm revoke", apps_html)

            # GET / with vyn_theme=dark renders data-theme="dark"
            req_dash = urllib.request.Request(
                f"{base}/?scope=&view=topics",
                headers={"Cookie": f"__Host-vyn_memory_token={sess_tok}; vyn_theme=dark"},
            )
            with urllib.request.urlopen(req_dash) as resp:
                dash_html = resp.read().decode("utf-8")
            self.assertIn('data-theme="dark"', dash_html)
        finally:
            httpd.shutdown()
            httpd.server_close()

    def test_confluence_tag_navigation_and_study_order(self) -> None:
        # Write three notes with explicit study order and overlapping DSA/sub-topic tags
        self.srv.op_write_note(
            self.conn,
            "owner",
            path="shared/dsa-queues.md",
            title="Queues and Rings",
            summary="FIFO queues and ring buffers.",
            tags=["dsa", "queues"],
            order=30,
            content="# Queues and Rings\n\n## Core\nFIFO ring.\n",
        )
        self.srv.op_write_note(
            self.conn,
            "owner",
            path="shared/dsa-bitwise.md",
            title="Bitwise Operations",
            summary="Masks, shifts and W1C.",
            tags=["dsa", "bitwise"],
            order=10,
            content="# Bitwise Operations\n\n## Core\nBit masks.\n",
        )
        self.srv.op_write_note(
            self.conn,
            "owner",
            path="shared/dsa-linked-list.md",
            title="Linked Lists",
            summary="Reversal and cycle detection.",
            tags=["dsa", "linked-list"],
            order=20,
            content="# Linked Lists\n\n## Core\nPointer reversal.\n",
        )

        # API: list notes filtered by tag returns exact study order (10 -> 20 -> 30)
        listed = self.srv.op_list_notes(self.conn, scope="shared", tag="DSA")
        self.assertEqual(listed["count"], 3)
        self.assertEqual(
            [n["path"] for n in listed["notes"]],
            ["shared/dsa-bitwise.md", "shared/dsa-linked-list.md", "shared/dsa-queues.md"],
        )

        # API: list tags returns counts
        tag_res = self.srv.op_list_tags(self.conn, scope="shared")
        tag_map = {t["tag"]: t["count"] for t in tag_res["tags"]}
        self.assertEqual(tag_map.get("dsa"), 3)
        self.assertEqual(tag_map.get("bitwise"), 1)
        self.assertEqual(tag_map.get("linked-list"), 1)
        self.assertEqual(tag_map.get("queues"), 1)

        # API: punctuation-only tag returns 0 instead of dropping filter; vault-wide tag preserves study order
        self.assertEqual(self.srv.op_list_notes(self.conn, scope="shared", tag="!!!")["count"], 0)
        vault_listed = self.srv.op_list_notes(self.conn, scope="", tag="dsa")
        self.assertEqual(
            [n["path"] for n in vault_listed["notes"]],
            ["shared/dsa-bitwise.md", "shared/dsa-linked-list.md", "shared/dsa-queues.md"],
        )

        # Inline YAML comments and booleans in _parse_sort_order; boolean/out-of-range order rejected in op_write_note
        self.assertEqual(self.srv._parse_sort_order({"order": "15 # step 2"}, "shared/x.md"), 15)
        self.assertEqual(self.srv._parse_sort_order({"order": True}, "shared/x.md"), 1000)
        with self.assertRaises(self.srv.MemoryError):
            self.srv.op_write_note(self.conn, "owner", path="shared/bad-ord.md", content="x", order=True)  # type: ignore[arg-type]
        with self.assertRaises(self.srv.MemoryError):
            self.srv.op_write_note(self.conn, "owner", path="shared/bad-ord.md", content="x", order=-1)

        # UI: Labels directory (?view=tags)
        tags_page = self.srv.render_dashboard_page(self.conn, "owner", scope_filter="shared", view="tags")
        self.assertIn("Labels in", tags_page)
        self.assertIn("#dsa", tags_page)
        self.assertIn("view=tags", tags_page)

        # UI: Tag collection (?tag=dsa) shows sub-topics and ordered sequence 1 -> 2 -> 3
        tag_page = self.srv.render_dashboard_page(self.conn, "owner", scope_filter="shared", tag_filter="dsa")
        self.assertIn("<h1>#dsa</h1>", tag_page)
        self.assertIn("#bitwise", tag_page)
        self.assertIn("#linked-list", tag_page)
        self.assertIn("#queues", tag_page)
        self.assertLess(tag_page.index("Bitwise Operations"), tag_page.index("Linked Lists"))
        self.assertLess(tag_page.index("Linked Lists"), tag_page.index("Queues and Rings"))

        # UI: Reader opened from ?tag=dsa shows back-to-#dsa banner, clickable page labels, and exact tag-scoped Prev/Next URLs
        reader_page = self.srv.render_dashboard_page(
            self.conn,
            "owner",
            scope_filter="shared",
            selected_note="shared/dsa-linked-list.md",
            tag_filter="dsa",
        )
        self.assertIn("Back to #dsa (3 pages)", reader_page)
        self.assertRegex(reader_page, r'class="pager-mid"[^>]*>shared \(\d+/\d+\)<')  # Prev/Next stays in the note's folder
        self.assertIn('class="pager-link pager-prev" href="/?scope=shared&note=shared/dsa-bitwise.md&tag=dsa"', reader_page)
        self.assertIn('class="pager-link pager-next" href="/?scope=shared&note=shared/dsa-queues.md&tag=dsa"', reader_page)
        self.assertIn('class="doc-tags-bar"', reader_page)

        # UI: Simultaneous q + tag keeps search mode clean (no contradictory #dsa banner/pager over search hits)
        mixed_page = self.srv.render_dashboard_page(
            self.conn,
            "owner",
            scope_filter="shared",
            selected_note="shared/dsa-linked-list.md",
            search_query="Pointer",
            tag_filter="dsa",
        )
        self.assertNotIn("Back to #dsa", mixed_page)
        self.assertNotIn("All #dsa", mixed_page)

    def test_move_note_rewrites_links(self) -> None:
        w = lambda path, body: self.srv.op_write_note(self.conn, "claude", path=path, content=body)  # noqa: E731
        w("projects/alpha/draft.md", "# Draft\n\nSee [[draft#Top]] myself.\n")
        w("shared/links.md", "# Links\n\n- [[projects/alpha/draft|the plan]]\n- [[draft]]\n- ![[Draft.md]]\n- [[drafty]]\n")
        res = self.srv.op_move_note(self.conn, "claude", path="projects/alpha/draft.md", new_path="projects/beta/final-plan.md")
        self.assertEqual(res["to"], "projects/beta/final-plan.md")
        self.assertFalse((self.vault_dir / "projects/alpha/draft.md").exists())
        links = (self.vault_dir / "shared/links.md").read_text()
        self.assertIn("[[projects/beta/final-plan|the plan]]", links)
        self.assertIn("- [[final-plan]]", links)
        self.assertIn("![[final-plan.md]]", links)
        self.assertIn("[[drafty]]", links)  # a different note's name is left alone
        self.assertIn("[[final-plan#Top]]", (self.vault_dir / "projects/beta/final-plan.md").read_text())
        backlinks = self.srv.op_read_note(self.conn, "projects/beta/final-plan.md")["backlinks"]
        self.assertIn("shared/links.md", backlinks)
        with self.assertRaises(self.srv.MemoryError):  # the target name is taken
            self.srv.op_move_note(self.conn, "claude", path="shared/links.md", new_path="projects/beta/final-plan.md")
        w("shared/x.md", "# X\n")
        with self.assertRaises(self.srv.MemoryPermissionError):  # claude cannot move into another agent's folder
            self.srv.op_move_note(self.conn, "claude", path="shared/x.md", new_path="agents/hermes/x.md")

    def test_note_order_set_keep_frontmatter_pager_and_move(self) -> None:
        srv, c = self.srv, self.conn
        w = lambda path, body, **kw: srv.op_write_note(c, "claude", path=path, content=body, **kw)  # noqa: E731
        listed = lambda scope: [n["path"].rsplit("/", 1)[-1] for n in srv.op_list_notes(c, scope)["notes"]]  # noqa: E731
        w("projects/book/00-map.md", "# Map\n\n[[alpha]] [[beta]] [[gamma]]\n")
        for name in ("alpha", "beta", "gamma"):
            w(f"projects/book/{name}.md", f"# {name}\n")
        # 1. set an order and list the folder: map (0) first, then by order, unordered (1000) last
        srv.op_set_order(c, "claude", path="projects/book/gamma.md", order=10)
        srv.op_set_order(c, "claude", path="projects/book/alpha.md", order=20)
        self.assertEqual(listed("projects/book"), ["00-map.md", "gamma.md", "alpha.md", "beta.md"])
        self.assertIn("# gamma", (self.vault_dir / "projects/book/gamma.md").read_text())  # body kept
        # 2. update without order keeps it; the order parameter sets it
        w("projects/book/alpha.md", "# alpha\n\nnew text\n")
        w("projects/book/beta.md", "# beta\n", order=15)
        self.assertEqual(listed("projects/book"), ["00-map.md", "gamma.md", "beta.md", "alpha.md"])
        # 3. front matter sent inside content is merged, not left as a second block
        w("projects/book/delta.md", "---\norder: 5\nsummary: d\n---\n# delta\n")
        text = (self.vault_dir / "projects/book/delta.md").read_text()
        self.assertEqual(text.count("---\n"), 2)
        self.assertEqual(listed("projects/book")[1], "delta.md")
        # 4. front matter edited by hand (Obsidian, CRLF) is picked up on reindex
        (self.vault_dir / "projects/book/epsilon.md").write_bytes(b"---\r\ntitle: e\r\norder: 12\r\n---\r\n# e\r\n")
        self.assertEqual(listed("projects/book")[3], "epsilon.md")
        # 5. Previous/Next on the website follows the order and stays in the folder
        w("projects/other/00-zzz.md", "# Other\n")
        page = srv.render_dashboard_page(c, "owner", selected_note="projects/book/epsilon.md", scope_filter="projects", session_token="s1")
        self.assertRegex(page, r'pager-prev" href="[^"]*note=projects/book/gamma\.md')
        self.assertRegex(page, r'pager-next" href="[^"]*note=projects/book/beta\.md')
        # reading modes (Chrome/Edge) get only the note: one <article>, and the tab shows the note's title
        self.assertEqual(page.count("<article class='doc-article'>"), 1)
        self.assertNotIn("pager-nav", page.split("<article class='doc-article'>")[1].split("</article>")[0])
        self.assertNotIn("<title>Vyn", page)
        # 6. folders are never mixed: the map's book_order puts "later" before "book", whatever the note orders
        w("projects/later/00-map.md", "---\nbook_order: 1\n---\n# Later\n")
        w("projects/later/x.md", "# x\n", order=900)
        srv.op_set_order(c, "claude", path="projects/book/00-map.md", order=0)
        w("projects/book/00-map.md", "---\nbook_order: 2\n---\n# Map\n\n[[alpha]] [[beta]] [[gamma]]\n")
        paths = [n["path"] for n in srv.op_list_notes(c, "projects")["notes"]]
        self.assertLess(paths.index("projects/later/x.md"), paths.index("projects/book/gamma.md"))
        # 7. a move keeps the order (also one that came from the file name) and rewrites links
        srv.op_move_note(c, "claude", path="projects/book/alpha.md", new_path="projects/book/omega.md")
        srv.op_move_note(c, "claude", path="projects/book/00-map.md", new_path="projects/book/contents.md")
        self.assertEqual(listed("projects/book"), ["contents.md", "delta.md", "gamma.md", "epsilon.md", "beta.md", "omega.md"])
        self.assertIn("[[omega]]", (self.vault_dir / "projects/book/contents.md").read_text())
        # 8. every client gets the move and set-order tools
        names = [t["name"] for t in srv.MCP_TOOLS]
        self.assertIn("memory_move_note", names)
        self.assertIn("memory_set_order", names)

    def test_cloudflare_security_hardening(self) -> None:
        # 1. Tag normalization caps length to <= 64 chars
        self.assertEqual(len(self.srv._normalize_tag("a" * 300)), 64)

        # 2. CF-Connecting-IP is ignored unless MEMORY_BEHIND_CLOUDFLARE=1, and must be a valid IP when enabled
        old_cf = os.environ.get("MEMORY_BEHIND_CLOUDFLARE")
        old_pub = self.srv.PUBLIC_URL
        try:
            os.environ.pop("MEMORY_BEHIND_CLOUDFLARE", None)
            self.assertEqual(self.srv._client_ip({"CF-Connecting-IP": "203.0.113.42"}, ("127.0.0.1", 1234)), "127.0.0.1")

            os.environ["MEMORY_BEHIND_CLOUDFLARE"] = "1"
            self.srv.PUBLIC_URL = "https://memory.example.com"
            self.assertEqual(self.srv._client_ip({"CF-Connecting-IP": "203.0.113.42"}, ("127.0.0.1", 1234)), "203.0.113.42")
            self.assertEqual(self.srv._client_ip({"CF-Connecting-IP": "not-an-ip, 1.2.3.4"}, ("127.0.0.1", 1234)), "127.0.0.1")

            # Start ephemeral server to test live HTTP->HTTPS 308 redirect, HSTS, COOP, Permissions-Policy, and HTTP API order validation
            class _NoRedir(urllib.request.HTTPRedirectHandler):
                def redirect_request(self, req, fp, code, msg, headers, newurl):  # type: ignore[override]
                    return None

            httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
            httpd.db = self.conn  # type: ignore[attr-defined]
            port = httpd.server_address[1]
            t = threading.Thread(target=httpd.serve_forever, daemon=True)
            t.start()
            base = f"http://127.0.0.1:{port}"
            opener = urllib.request.build_opener(_NoRedir())
            try:
                # Plaintext via Cloudflare X-Forwarded-Proto: http (and comma-separated) -> 308 Permanent Redirect to HTTPS
                for xfp_val in ("http", "http, https"):
                    req_http = urllib.request.Request(f"{base}/login?scope=career", headers={"X-Forwarded-Proto": xfp_val})
                    with self.assertRaises(urllib.error.HTTPError) as ctx:
                        opener.open(req_http)
                    self.assertEqual(ctx.exception.code, 308)
                    self.assertEqual(ctx.exception.headers.get("Location"), "https://memory.example.com/login?scope=career")
                    self.assertIsNone(ctx.exception.headers.get("Strict-Transport-Security"))
                    ctx.exception.close()

                # HEAD and POST plaintext requests -> 308 (POST also sets Connection: close)
                req_head = urllib.request.Request(f"{base}/login", method="HEAD", headers={"X-Forwarded-Proto": "http"})
                with self.assertRaises(urllib.error.HTTPError) as ctx_h:
                    opener.open(req_head)
                self.assertEqual(ctx_h.exception.code, 308)
                ctx_h.exception.close()

                req_post = urllib.request.Request(
                    f"{base}/mcp",
                    data=b"{}",
                    method="POST",
                    headers={"Content-Type": "application/json", "X-Forwarded-Proto": "http"},
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx_p:
                    opener.open(req_post)
                self.assertEqual(ctx_p.exception.code, 308)
                self.assertEqual(ctx_p.exception.headers.get("Location"), "https://memory.example.com/mcp")
                self.assertEqual((ctx_p.exception.headers.get("Connection") or "").lower(), "close")
                ctx_p.exception.close()

                # Open-redirect sanitization on 308 (backslash & absolute-URI targets -> /)
                import http.client
                for evil_target in ("/\\evil.com/phish", "https://evil.com/phish"):
                    raw_conn = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
                    try:
                        raw_conn.request("GET", evil_target, headers={"X-Forwarded-Proto": "http"})
                        raw_resp = raw_conn.getresponse()
                        raw_resp.read()
                        self.assertEqual(raw_resp.status, 308)
                        self.assertEqual(raw_resp.getheader("Location"), "https://memory.example.com/")
                    finally:
                        raw_conn.close()

                # HTTP/1.1 keep-alive connection reuse across schemes (HTTPS -> HTTP -> direct loopback on ONE socket)
                ka_conn = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
                try:
                    ka_conn.request("GET", "/health", headers={"X-Forwarded-Proto": "https"})
                    r1 = ka_conn.getresponse()
                    r1.read()
                    self.assertEqual(r1.status, 200)
                    self.assertIn("max-age=31536000", r1.getheader("Strict-Transport-Security") or "")

                    ka_conn.request("GET", "/login", headers={"X-Forwarded-Proto": "http"})
                    r2 = ka_conn.getresponse()
                    r2.read()
                    self.assertEqual(r2.status, 308)
                    self.assertEqual(r2.getheader("Location"), "https://memory.example.com/login")
                    self.assertIsNone(r2.getheader("Strict-Transport-Security"))

                    ka_conn.request("GET", "/health")
                    r3 = ka_conn.getresponse()
                    r3.read()
                    self.assertEqual(r3.status, 200)
                    self.assertIsNone(r3.getheader("Strict-Transport-Security"))
                finally:
                    ka_conn.close()

                # Plaintext via CF-Visitor: {"scheme":"http"} (including unrecognized XFP fallback) -> 308 Redirect
                req_cfv = urllib.request.Request(
                    f"{base}/?tag=dsa",
                    headers={"X-Forwarded-Proto": "weird", "CF-Visitor": '{"scheme":"http"}'},
                )
                with self.assertRaises(urllib.error.HTTPError) as ctx2:
                    opener.open(req_cfv)
                self.assertEqual(ctx2.exception.code, 308)
                self.assertEqual(ctx2.exception.headers.get("Location"), "https://memory.example.com/?tag=dsa")
                ctx2.exception.close()

                # Internal/loopback request without Cloudflare proto headers -> 200 OK and NO HSTS over plaintext HTTP!
                with opener.open(f"{base}/health") as r_int:
                    self.assertEqual(r_int.status, 200)
                    self.assertIsNone(r_int.headers.get("Strict-Transport-Security"))

                # HTTPS via Cloudflare (both X-Forwarded-Proto and CF-Visitor) -> 200 OK with HSTS, Permissions-Policy, COOP, CSP
                for hdrs in ({"X-Forwarded-Proto": "https"}, {"CF-Visitor": '{"scheme":"https"}'}):
                    req_https = urllib.request.Request(f"{base}/login", headers=hdrs)
                    with opener.open(req_https) as r_https:
                        self.assertEqual(r_https.status, 200)
                        self.assertIn("max-age=31536000", r_https.headers.get("Strict-Transport-Security", ""))
                        self.assertIn("camera=()", r_https.headers.get("Permissions-Policy", ""))
                        self.assertEqual(r_https.headers.get("Cross-Origin-Opener-Policy"), "same-origin")

                # /login redirecting to /oauth/authorize omits COOP to preserve OAuth popup window.opener
                req_oauth_login = urllib.request.Request(
                    f"{base}/login?next=%2Foauth%2Fauthorize%3Fclient_id%3Ddemo",
                    headers={"X-Forwarded-Proto": "https"},
                )
                with opener.open(req_oauth_login) as r_ol:
                    self.assertEqual(r_ol.status, 200)
                    self.assertIsNone(r_ol.headers.get("Cross-Origin-Opener-Policy"))

                # HTTP API POST /api/v1/note rejects boolean and float order with HTTP 400
                for bad_order in (True, False, 1.5, -5):
                    req_bad = urllib.request.Request(
                        f"{base}/api/v1/note",
                        data=json.dumps({"path": "shared/api-ord.md", "content": "hi", "order": bad_order}).encode("utf-8"),
                        method="POST",
                        headers={
                            "Content-Type": "application/json",
                            "Authorization": f"Bearer {self.env_patch['MEMORY_CLAUDE_TOKEN']}",
                            "X-Forwarded-Proto": "https",
                        },
                    )
                    with self.assertRaises(urllib.error.HTTPError) as ctx_ord:
                        opener.open(req_bad)
                    self.assertEqual(ctx_ord.exception.code, 400)
                    ctx_ord.exception.close()
            finally:
                httpd.shutdown()
                httpd.server_close()
        finally:
            self.srv.PUBLIC_URL = old_pub
            if old_cf is None:
                os.environ.pop("MEMORY_BEHIND_CLOUDFLARE", None)
            else:
                os.environ["MEMORY_BEHIND_CLOUDFLARE"] = old_cf

    def test_v15_pagination_checklists_gzip_archive_links_and_theme(self) -> None:
        import gzip as gzip_mod

        # 1. Task checklist rendering & print stylesheet
        md_html = self.srv.render_markdown_html("- [x] Shipped feature\n- [X] Verified\n- [ ] Follow up\n- Plain bullet\n")
        self.assertIn('class="task-item task-done"', md_html)
        self.assertIn('class="task-item task-todo"', md_html)
        self.assertIn("✓", md_html)
        self.assertIn("<li>Plain bullet</li>", md_html)
        self.assertIn("@media print", self.srv.DASHBOARD_CSS)

        # 2. Optional dashboard.theme hex overrides (valid accepted, invalid ignored/rejected)
        th_css = self.srv._theme_overrides_css({"accent": "#112233", "accent_dark": "#aabbcc", "accent_soft": "javascript:alert(1)"})
        self.assertIn("--accent: #112233;", th_css)
        self.assertIn("--accent: #aabbcc;", th_css)
        self.assertNotIn("javascript:", th_css)

        # 3. Search pagination (op_search offset/has_more + Web UI page=1 & page=2)
        for idx in range(45):
            self.srv.op_write_note(
                self.conn,
                "claude",
                path=f"projects/pager/note-{idx:02d}.md",
                content=f"# Pager Note {idx:02d}\n\nPaginationKeyword token {idx}.\n",
                scope="projects/pager",
                tags=["paging"],
            )
        p1 = self.srv.op_search(self.conn, query="PaginationKeyword", scope="projects/pager", limit=10, offset=0)
        p2 = self.srv.op_search(self.conn, query="PaginationKeyword", scope="projects/pager", limit=10, offset=10)
        self.assertEqual(p1["notes_total"], 45)
        self.assertEqual(len(p1["notes"]), 10)
        self.assertTrue(p1["has_more"])
        self.assertEqual(p2["offset"], 10)
        self.assertNotEqual({n["path"] for n in p1["notes"]}, {n["path"] for n in p2["notes"]})

        ui_p1 = self.srv.render_dashboard_page(self.conn, "owner", scope_filter="projects", search_query="PaginationKeyword", page=1)
        ui_p2 = self.srv.render_dashboard_page(self.conn, "owner", scope_filter="projects", search_query="PaginationKeyword", page=2)
        self.assertIn("Showing <strong>1–40</strong> of <strong>45</strong> pages", ui_p1)
        self.assertIn("page=2", ui_p1)
        self.assertIn("Showing <strong>41–45</strong> of <strong>45</strong> pages", ui_p2)
        self.assertIn("page=1", ui_p2)

        # 4. op_recent_notes, op_check_links (broken links + orphans), and op_archive_note (.trash + broken_backlinks)
        self.srv.op_write_note(
            self.conn, "claude", path="projects/hygiene/hub.md",
            content="# Hub\n\nSee [[target]] and [[does-not-exist]].\n", scope="projects/hygiene", tags=["hygiene"],
        )
        self.srv.op_write_note(
            self.conn, "claude", path="projects/hygiene/target.md",
            content="# Target\n\nLinked from hub.\n", scope="projects/hygiene",
        )
        self.srv.op_write_note(
            self.conn, "claude", path="projects/hygiene/orphan.md",
            content="# Orphan\n\nNo links in or out.\n", scope="projects/hygiene",
        )
        recent = self.srv.call_mcp_tool(self.conn, "claude", "memory_recent", {"scope": "projects/hygiene", "limit": 5})
        self.assertEqual(recent["count"], 3)
        tags_res = self.srv.call_mcp_tool(self.conn, "claude", "memory_list_tags", {"scope": "projects/hygiene"})
        self.assertTrue(any(t["tag"] == "hygiene" for t in tags_res["tags"]))

        links_res = self.srv.call_mcp_tool(self.conn, "claude", "memory_check_links", {"scope": "projects/hygiene"})
        self.assertEqual(links_res["broken_links_total"], 1)
        self.assertEqual(links_res["broken_links"][0]["target_slug"], "does-not-exist")
        self.assertIn("projects/hygiene/orphan.md", links_res["orphan_notes"])
        self.assertNotIn("projects/hygiene/target.md", links_res["orphan_notes"])

        # Archiving outside writable scope is forbidden
        self.srv.op_write_note(self.conn, "claude", path="agents/claude/only-claude.md", content="# Private\n", scope="agents/claude")
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.op_archive_note(self.conn, "chatgpt", path="agents/claude/only-claude.md")
        # Archiving target.md moves it to .trash/YYYY-MM-DD/..., removes from index, and reports hub.md as broken_backlinks
        arch = self.srv.call_mcp_tool(
            self.conn, "claude", "memory_archive_note", {"path": "projects/hygiene/target.md", "reason": "Merged"}
        )
        self.assertEqual(arch["status"], "archived")
        self.assertTrue(str(arch["archived_to"]).startswith(".trash/"))
        self.assertIn("projects/hygiene/hub.md", arch["broken_backlinks"])
        self.assertFalse((self.vault_dir / "projects/hygiene/target.md").exists())
        self.assertTrue((self.vault_dir / str(arch["archived_to"])).is_file())
        with self.assertRaises(self.srv.MemoryError):
            self.srv.op_read_note(self.conn, "projects/hygiene/target.md")
        # Direct access to .trash is refused
        with self.assertRaises(self.srv.MemoryPermissionError):
            self.srv.normalize_note_path(str(arch["archived_to"]))

        # 5. Live HTTP: gzip compression, Vary header, gzip;q=0 opt-out, /api/v1/recent, /api/v1/check-links, POST /api/v1/archive
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            sess_tok = self.srv._mint_web_session(self.conn, "owner@example.com")
            req_gz = urllib.request.Request(
                f"{base}/?scope=projects&q=PaginationKeyword&page=2",
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Accept-Encoding": "gzip, deflate",
                },
            )
            with urllib.request.urlopen(req_gz) as r_gz:
                self.assertEqual(r_gz.headers.get("Content-Encoding"), "gzip")
                self.assertEqual(r_gz.headers.get("Vary"), "Accept-Encoding")
                raw_gz = r_gz.read()
                decoded_html = gzip_mod.decompress(raw_gz).decode("utf-8")
                self.assertIn("Showing <strong>41–45</strong> of <strong>45</strong> pages", decoded_html)

            req_nogz = urllib.request.Request(
                f"{base}/?scope=projects&q=PaginationKeyword&page=1",
                headers={
                    "Cookie": f"__Host-vyn_memory_token={sess_tok}",
                    "Accept-Encoding": "gzip;q=0",
                },
            )
            with urllib.request.urlopen(req_nogz) as r_nogz:
                self.assertIsNone(r_nogz.headers.get("Content-Encoding"))
                self.assertEqual(r_nogz.headers.get("Vary"), "Accept-Encoding")
                self.assertIn("Showing <strong>1–40</strong> of <strong>45</strong> pages", r_nogz.read().decode("utf-8"))

            auth_h = {"Authorization": f"Bearer {self.env_patch['MEMORY_CLAUDE_TOKEN']}"}
            with urllib.request.urlopen(urllib.request.Request(f"{base}/api/v1/recent?scope=projects/hygiene&limit=5", headers=auth_h)) as r_rec:
                rec_data = json.loads(r_rec.read().decode("utf-8"))
                self.assertEqual(rec_data["count"], 2)
            with urllib.request.urlopen(urllib.request.Request(f"{base}/api/v1/check-links?scope=projects/hygiene", headers=auth_h)) as r_chk:
                chk_data = json.loads(r_chk.read().decode("utf-8"))
                self.assertEqual(chk_data["broken_links_total"], 2)  # does-not-exist + newly archived target
            req_arch = urllib.request.Request(
                f"{base}/api/v1/archive",
                data=json.dumps({"path": "projects/hygiene/orphan.md", "reason": "Cleanup"}).encode("utf-8"),
                method="POST",
                headers={**auth_h, "Content-Type": "application/json"},
            )
            with urllib.request.urlopen(req_arch) as r_arch:
                arch_http = json.loads(r_arch.read().decode("utf-8"))
                self.assertEqual(arch_http["status"], "archived")
                self.assertEqual(arch_http["broken_backlinks"], [])
        finally:
            httpd.shutdown()
            httpd.server_close()

    def test_simplify_regressions(self) -> None:
        # 1. Scope normalization for bare 'agents'/'agent' and Hermes 'main' alias
        self.assertEqual(self.srv.normalize_scope("agents"), "agents")
        self.assertEqual(self.srv.normalize_scope("agent"), "agents")
        self.assertEqual(self.srv.infer_vault_scope("agents/main/note.md"), "agents/default")

        # 2. normalize_note_path('.') raises MemoryError instead of IndexError
        for bad in (".", "./", "./.", "/"):
            with self.assertRaises(self.srv.MemoryError):
                self.srv.normalize_note_path(bad)

        # 3. Frontmatter: Obsidian block YAML tags, EOF ---, empty block, and round-trip quoting
        meta_block, body_block = self.srv.parse_frontmatter(
            "---\ntitle: \"[Draft] Note\"\ntags:\n  - alpha\n  - \"beta\"\n---"
        )
        self.assertEqual(meta_block["title"], "[Draft] Note")
        self.assertEqual(meta_block["tags"], ["alpha", "beta"])
        self.assertEqual(body_block, "")
        meta_empty, body_empty = self.srv.parse_frontmatter("---\n---\n# Hello\n")
        self.assertEqual(meta_empty, {})
        self.assertIn("# Hello", body_empty)
        roundtrip_text = self.srv.format_frontmatter(
            {"title": '[Draft] Use "quotes"', "summary": "ok", "tags": ["t1"]},
            "# Body\n",
        )
        rt_meta, _ = self.srv.parse_frontmatter(roundtrip_text)
        self.assertEqual(rt_meta["title"], '[Draft] Use "quotes"')

        # 4. Wikilinks: case-insensitive read, qualified link scoping, backlinks, and broken qualified link check
        self.srv.op_write_note(
            self.conn, "claude",
            path="projects/alpha/target.md",
            content="# Alpha Target\n",
            scope="projects/alpha",
        )
        self.srv.op_write_note(
            self.conn, "claude",
            path="projects/beta/target.md",
            content="# Beta Target\n",
            scope="projects/beta",
        )
        self.srv.op_write_note(
            self.conn, "claude",
            path="projects/alpha/caller.md",
            content="# Caller\n\nSee [[projects/alpha/target]] and [[projects/missing/target]].\n",
            scope="projects/alpha",
        )
        ci_note = self.srv.op_read_note(self.conn, "PROJECTS/ALPHA/TARGET.MD")
        self.assertEqual(ci_note["path"], "projects/alpha/target.md")
        self.assertIn("projects/alpha/caller.md", ci_note["backlinks"])
        caller_note = self.srv.op_read_note(self.conn, "projects/alpha/caller.md")
        self.assertEqual([n["path"] for n in caller_note["connected_notes"]], ["projects/alpha/target.md"])
        chk = self.srv.op_check_links(self.conn, scope="projects/alpha")
        broken_slugs = [b["target_slug"] for b in chk["broken_links"]]
        self.assertIn("projects/missing/target", broken_slugs)

        # 5. Move note: cross-scope updates frontmatter scope, and ambiguous bare [[target]] is not rewritten
        self.srv.op_write_note(
            self.conn, "claude",
            path="projects/alpha/ambig.md",
            content="# Ambig\n\nBare [[target]] and exact [[projects/alpha/target]].\n",
            scope="projects/alpha",
        )
        moved = self.srv.op_move_note(
            self.conn, "claude",
            path="projects/alpha/target.md",
            new_path="career/gamma/moved-target.md",
        )
        self.assertEqual(moved["scope"], "career/gamma")
        moved_disk = (self.vault_dir / "career/gamma/moved-target.md").read_text(encoding="utf-8")
        moved_meta, _ = self.srv.parse_frontmatter(moved_disk)
        self.assertEqual(moved_meta["scope"], "career/gamma")
        ambig_disk = (self.vault_dir / "projects/alpha/ambig.md").read_text(encoding="utf-8")
        self.assertIn("Bare [[target]]", ambig_disk)
        self.assertIn("exact [[career/gamma/moved-target]]", ambig_disk)

        # 6. Markdown rendering: [[note#Heading|Label]], escaped \| pipes, and LaTeX vs Windows path
        html_wl = self.srv.render_markdown_html(
            "See [[projects/alpha/ambig#Top|Jump]]\n\n| Expr | Note |\n| --- | --- |\n| a \\| b | ok |\n",
            {},
        )
        self.assertIn("Jump</a>", html_wl)
        self.assertNotIn("[[", html_wl)
        self.assertIn("<td>a | b</td><td>ok</td>", html_wl)
        self.assertEqual(self.srv._clean_latex_inline(r"$a \leq b \geq c \neq d$"), "a ≤ b ≥ c ≠ d")
        self.assertEqual(self.srv._clean_latex_inline(r"C:\tools\new_file.txt"), r"C:\tools\new_file.txt")

        # 7. Punctuation-only search returns empty instead of dumping the vault
        punct = self.srv.op_search(self.conn, query="??? !!!")
        self.assertEqual(punct["facts"], [])
        self.assertEqual(punct["notes"], [])

        # 8. Upload with vault-path filename and empty scope preserves folder
        up_vault = self.srv.op_upload_document(
            self.conn,
            "claude",
            filename="projects/alpha/sub-upload.md",
            base64_content=base64.b64encode(b"# Sub Upload\n\nBody.\n").decode("ascii"),
            scope="",
        )
        self.assertEqual(up_vault["path"], "projects/alpha/sub-upload.md")
        self.assertEqual(up_vault["scope"], "projects/alpha")

        # 9. Expired OAuth token must not update last_used
        expired_tok = "vmt_expired_regression_test"
        exp_hash = hashlib.sha256(expired_tok.encode()).hexdigest()
        with self.srv.DB_LOCK:
            self.conn.execute(
                "INSERT INTO oauth_tokens(token_hash, actor, client_id, parent, label, last_used, created_at, expires_at) VALUES (?, 'claude', 'c1', 'claude', 'exp', 0, 100, 101)",
                (exp_hash,),
            )
            self.conn.commit()
        self.assertIsNone(self.srv.resolve_actor_from_token(expired_tok, self.conn))
        last_used = self.conn.execute(
            "SELECT last_used FROM oauth_tokens WHERE token_hash = ?", (exp_hash,)
        ).fetchone()[0]
        self.assertEqual(last_used, 0)

        # 10. Live HTTP: DELETE /mcp (401 / 200 / 405), HEAD /favicon.ico (0 bytes), OAuth Basic client_id
        httpd = ThreadingHTTPServer(("127.0.0.1", 0), self.srv.MemoryHTTPHandler)
        httpd.db = self.conn  # type: ignore[attr-defined]
        port = httpd.server_address[1]
        thread = threading.Thread(target=httpd.serve_forever, daemon=True)
        thread.start()
        base = f"http://127.0.0.1:{port}"
        try:
            with self.assertRaises(urllib.error.HTTPError) as ctx_unauth:
                urllib.request.urlopen(urllib.request.Request(f"{base}/mcp", method="DELETE"))
            self.assertEqual(ctx_unauth.exception.code, 401)
            ctx_unauth.exception.close()

            auth_h = {"Authorization": f"Bearer {self.env_patch['MEMORY_CLAUDE_TOKEN']}"}
            with urllib.request.urlopen(urllib.request.Request(f"{base}/mcp", method="DELETE", headers=auth_h)) as r_del:
                self.assertEqual(r_del.status, 200)
                self.assertEqual(json.loads(r_del.read().decode()), {"ok": True})

            with self.assertRaises(urllib.error.HTTPError) as ctx_405:
                urllib.request.urlopen(urllib.request.Request(f"{base}/api/v1/briefing", method="DELETE", headers=auth_h))
            self.assertEqual(ctx_405.exception.code, 405)
            ctx_405.exception.close()

            with urllib.request.urlopen(urllib.request.Request(f"{base}/favicon.ico", method="HEAD")) as r_fav:
                self.assertEqual(r_fav.status, 200)
                self.assertEqual(r_fav.read(), b"")

            # OAuth token exchange with Authorization: Basic client_id
            verifier = "basic-auth-pkce-verifier-0123456789-abcdefgh"
            challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).decode().rstrip("=")
            code_raw = "basic-auth-test-code"
            claude_parent = "role:" + hashlib.sha256(self.env_patch["MEMORY_CLAUDE_TOKEN"].encode()).hexdigest()
            with self.srv.DB_LOCK:
                self.conn.execute(
                    "INSERT INTO oauth_codes(code_hash, actor, client_id, redirect_uri, code_challenge, resource, parent, expires_at) VALUES (?, 'claude', 'basic-client', 'https://chatgpt.com/cb', ?, '', ?, ?)",
                    (hashlib.sha256(code_raw.encode()).hexdigest(), challenge, claude_parent, time.time() + 300),
                )
                self.conn.commit()
            basic_hdr = "Basic " + base64.b64encode(b"basic-client:unused-secret").decode("ascii")
            tok_req = urllib.request.Request(
                f"{base}/oauth/token",
                data=urllib.parse.urlencode({
                    "grant_type": "authorization_code",
                    "code": code_raw,
                    "code_verifier": verifier,
                    "redirect_uri": "https://chatgpt.com/cb",
                }).encode(),
                headers={"Authorization": basic_hdr},
                method="POST",
            )
            with urllib.request.urlopen(tok_req) as r_tok:
                tok_data = json.loads(r_tok.read().decode())
                self.assertEqual(self.srv.resolve_actor_from_token(tok_data["access_token"], self.conn), "claude")
        finally:
            self.srv._clear_auth_failures("127.0.0.1")
            httpd.shutdown()
            httpd.server_close()

    def test_notes_fts_rowid_migration_and_sync(self) -> None:
        # Write a note, then deliberately misalign notes_fts.rowid like a legacy DB
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="shared/fts-rowid-test.md",
            title="Rowid Sync Note",
            content="Initial unique token xylophonealpha.\n",
            mode="replace",
            tags=["fts", "rowid"],
        )
        note_row = self.conn.execute(
            "SELECT rowid FROM notes WHERE path = ?", ("shared/fts-rowid-test.md",)
        ).fetchone()
        self.assertIsNotNone(note_row)
        note_rowid = note_row["rowid"]

        # Simulate legacy DB where notes_fts had an unrelated rowid
        with self.srv.DB_LOCK:
            self.conn.execute("DELETE FROM notes_fts")
            self.conn.execute(
                "INSERT INTO notes_fts(rowid, path, scope, title, summary, tags, body) VALUES (?, ?, ?, ?, ?, ?, ?)",
                (note_rowid + 500, "shared/fts-rowid-test.md", "shared", "Rowid Sync Note", "", "fts rowid", "Initial unique token xylophonealpha.\n"),
            )
            self.conn.commit()
            self.srv.ensure_schema_migrations(self.conn)

        fts_row = self.conn.execute(
            "SELECT rowid, path FROM notes_fts WHERE path = ?", ("shared/fts-rowid-test.md",)
        ).fetchone()
        self.assertEqual(fts_row["rowid"], note_rowid)

        found = self.srv.op_search(self.conn, query="xylophonealpha")
        self.assertEqual([n["path"] for n in found["notes"]], ["shared/fts-rowid-test.md"])

        # Update note -> old token gone, new token searchable, rowid still aligned
        self.srv.op_write_note(
            self.conn,
            "claude",
            path="shared/fts-rowid-test.md",
            title="Rowid Sync Note Updated",
            content="Updated unique token zephyrbeta.\n",
            mode="replace",
            tags=["fts"],
        )
        self.assertEqual(self.srv.op_search(self.conn, query="xylophonealpha")["notes"], [])
        found2 = self.srv.op_search(self.conn, query="zephyrbeta")
        self.assertEqual([n["path"] for n in found2["notes"]], ["shared/fts-rowid-test.md"])

        # Archive note -> removed from notes and notes_fts cleanly
        self.srv.op_archive_note(self.conn, "claude", path="shared/fts-rowid-test.md", reason="done")
        self.assertEqual(self.srv.op_search(self.conn, query="zephyrbeta")["notes"], [])
        self.assertIsNone(
            self.conn.execute("SELECT rowid FROM notes_fts WHERE rowid = ?", (note_rowid,)).fetchone()
        )


if __name__ == "__main__":
    unittest.main()
