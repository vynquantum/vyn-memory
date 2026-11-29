# Rename / move notes with link updates

**What it does.** Renames or moves a vault note (or an uploaded PDF/DOCX) and rewrites every
`[[wikilink]]` and `![[embed]]` in other notes that pointed at the old name, so nothing breaks.
Aliases (`[[old|text]]`) and heading links (`[[old#Heading]]`) are kept; only the target changes.
Links by full path (`[[projects/a/old]]`), path with `.md`, file name, or bare name are all matched.

**How to use it.**
- MCP: `memory_move_note` with `path` and `new_path`.
- CLI: `M move-note <old/path.md> <new/path.md>` (skill `vyn-memory`).
- HTTP: `POST /api/v1/move` `{"path", "new_path"}`.

The result lists `links_updated_in`, the notes whose links were rewritten.

**Rules.** The caller needs write access to both the old and the new location. A taken target name,
a changed file type, symlinks and hard links are refused. Notes in other folders that link to the
moved file get only that link target rewritten (a mechanical fix, no other content changes), even
if the caller can't otherwise write there. `personal/` is never indexed, so it is never touched.

**Where it lives.** `op_move_note` in `server.py`; test `test_move_note_rewrites_links`.

**Still to do.** No rename button in the web dashboard yet. Plain Markdown links `[text](old.md)` are
not rewritten (the vault uses wikilinks). Renaming in the Obsidian app itself is handled by Obsidian's
own "Automatically update internal links" setting.
