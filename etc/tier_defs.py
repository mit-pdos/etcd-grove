"""The modules of `etc/tier-defs.txt`: lemma modules that declare a `<F>.wp_proof<Variant>` but are in
the defs tier (CLAUDE.md, "Import tiers"). `etc/tier-check.py` keeps them there, and the generators of
the linking files do not link their theorems (a caller's proof applies them itself)."""
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIST = os.path.join(ROOT, "etc", "tier-defs.txt")
_mods = None


def tier_defs():
    """The listed modules (read once)."""
    global _mods
    if _mods is None:
        _mods = set()
        if os.path.exists(LIST):
            with open(LIST) as f:
                _mods = {b for b in (line.split("#", 1)[0].strip() for line in f) if b}
    return _mods


def is_tier_defs(m):
    """Whether a module (its name, or its file's path) is listed."""
    if m.endswith(".lean"):
        m = os.path.relpath(os.path.abspath(m), ROOT)[:-5].replace(os.sep, ".")
    return m in tier_defs()
