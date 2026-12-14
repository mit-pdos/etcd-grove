"""A cache of Lean runs' outputs, keyed by everything a run can depend on (shared by
`etc/model-param-check.py` and `etc/tcb-report.py`'s `etc/proof_roots.py`).

A run's key (`KeyContext.key`) is a SHA-256 of: its command line after the script (options and
modules, in order); the content of every built module it imports, transitively (for each module the
SHA-256 of its `.olean`, `.olean.server`, `.olean.private`, `.ilean` and `.ir`, missing ones
recorded as missing, whichever package it is in); the toolchain (`lean --version`, the `lean`
binary, every `.olean` of its `lib/lean`); the check's scripts, `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain`, the manifest Lake reads (`--packages=` in `$LAKE_OPTS`) and
the Perennial checkout's `HEAD`; the environment variables of the check's prefixes and `LEAN*` but
`LEAN_PATH`.

The import closure is read off each module's `.ilean` (`directImports`: every import Lean compiled
the module with, public or not, `import all` and `meta` ones too), which Lean writes with the
`.olean` in the same compile: not off Lake's `.trace` files, which list no imports when Lake
restored the build from its artifact cache (`{"synthetic": true}`: 34196 of 34244 traces of a
VM worktree, 2026-12-03, so the key covered a group's roots only and a stale entry was served after
an imported module changed). The `.ilean` parsed is the one hashed (its bytes' SHA-256 must be the
key's); a module without `.olean` or `.ilean`, other than the toolchain's, refuses the cache. File
hashes are memoized per worktree by path, size, inode, mtime and ctime. An entry is written to a
temporary file and renamed into place, carries the SHA-256 of its body (checked on read), and a
failed run is never cached.
"""
import concurrent.futures
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, "etc"))
import proof_roots  # noqa: E402

CORE_ROOTS = ("Init", "Lean", "Std", "Lake")
OLEAN_EXTS = (".olean", ".olean.server", ".olean.private", ".ilean", ".ir")


class NoCache(Exception):
    pass


class Hasher:
    """SHA-256 of files, memoized by (path, size, inode, mtime, ctime) in `.lake/`."""

    def __init__(self, path):
        self.path = path
        try:
            with open(self.path) as f:
                self.memo = json.load(f)
        except (OSError, ValueError):
            self.memo = {}
        self.used = {}
        self.dirs = {}  # realpath of the directories (os.path.realpath per file was most of a key's time)

    def real(self, p):
        d, f = os.path.split(os.path.abspath(p))
        r = self.dirs.get(d)
        if r is None:
            r = self.dirs[d] = os.path.realpath(d)
        return os.path.join(r, f)

    @staticmethod
    def _stat_key(st):
        return f"{st.st_size}:{st.st_ino}:{st.st_mtime_ns}:{st.st_ctime_ns}"

    @staticmethod
    def _content_key(st):
        # what a write changes (the ctime also moves when another worktree hard-links the same
        # artifact from Lake's cache: not a change of the content)
        return (st.st_size, st.st_ino, st.st_mtime_ns)

    @staticmethod
    def _sha(path):
        h = hashlib.sha256()
        with open(path, "rb") as f:
            while True:
                b = f.read(1 << 20)
                if not b:
                    break
                h.update(b)
        return h.hexdigest()

    def hash_many(self, paths):
        """{path: "<size>:<sha256>" or "missing"} for every path (memoized by its directory's
        realpath and its name)."""
        out, todo = {}, []
        for q in paths:
            p = self.real(q)
            try:
                st = os.stat(p)
            except FileNotFoundError:
                out[q] = "missing"
                continue
            k = self._stat_key(st)
            m = self.memo.get(p)
            if m and m[0] == k:
                out[q] = f"{st.st_size}:{m[1]}"
                self.used[p] = m
            else:
                todo.append((p, k, self._content_key(st), q))
        def sha(t):
            return self._content_key(os.stat(t[0])), self._sha(t[0])
        with concurrent.futures.ThreadPoolExecutor(16) as ex:
            for (p, k, ck0, q), (ck, h) in zip(todo, ex.map(sha, todo)):
                # the file must not have changed while it was read
                if not ck0 == ck == self._content_key(os.stat(p)):
                    raise NoCache(f"{p} changed while it was hashed")
                # memoized only once its mtime is in the past by more than a timestamp's
                # granularity (a file rewritten within the same tick, same size and inode, would
                # keep the stat key: "racy git")
                if ck[2] < time.time_ns() - 2_000_000_000:
                    self.memo[p] = self.used[p] = [k, h]
                out[q] = f"{ck0[0]}:{h}"
        return out

    def save(self):
        try:
            with tempfile.NamedTemporaryFile("w", dir=os.path.dirname(self.path), delete=False) as f:
                json.dump(self.used, f)
            os.replace(f.name, self.path)
        except OSError:
            pass


def _sha_text(data):
    return hashlib.sha256(data.encode() if isinstance(data, str) else data).hexdigest()


class KeyContext:
    """What every run's key shares: the library directories, the toolchain, the scripts."""

    def __init__(self, env, version, scripts, env_prefixes, hashes_path, lean_path=None):
        self.hasher = Hasher(hashes_path)

        def out(*cmd, use_lake=True):
            full = proof_roots.lake("env", *cmd) if use_lake else list(cmd)
            r = subprocess.run(full, cwd=ROOT, env=env,
                               capture_output=True, text=True, check=False)
            if r.returncode != 0:
                raise NoCache(f"`{' '.join(full)}` failed: {r.stderr.strip()[:300]}")
            return r.stdout.strip()

        def lean_out(*args):
            try:
                return out("lean", *args, use_lake=False)
            except NoCache:
                return out("lean", *args, use_lake=True)

        lp = lean_path if lean_path is not None else out("printenv", "LEAN_PATH")
        self.lean_path = [d for d in lp.split(os.pathsep) if d]
        prefix = lean_out("--print-prefix")
        self.core_lib = os.path.join(prefix, "lib", "lean")
        lean_bin = os.path.join(prefix, "bin", "lean")
        core = sorted(os.path.join(dp, f) for dp, _, fs in os.walk(self.core_lib) for f in fs
                      if f.endswith(OLEAN_EXTS))
        if not core:
            raise NoCache(f"no .olean under {self.core_lib}")
        files = [os.path.join(ROOT, "etc", f) for f in scripts]
        files += [os.path.join(ROOT, f) for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
        manifest = os.path.join(ROOT, "lake-manifest.json")
        opts = os.environ.get("LAKE_OPTS", "").split()
        for i, o in enumerate(opts):
            if o.startswith("--packages="):
                manifest = os.path.join(ROOT, o.split("=", 1)[1])
            elif o == "--packages" and i + 1 < len(opts):
                manifest = os.path.join(ROOT, opts[i + 1])
        files.append(manifest)
        hashes = self.hasher.hash_many([lean_bin] + files + core)
        perennial_head = subprocess.run(["git", "-C", proof_roots.PERENNIAL, "rev-parse", "HEAD"],
                                        capture_output=True, text=True).stdout.strip() or "?"
        self.common = {
            "version": version,
            "lean --version": lean_out("--version"),
            "lean binary": hashes[lean_bin],
            "core olean": _sha_text("\n".join(
                f"{os.path.relpath(p, self.core_lib)} {hashes[p]}" for p in core)),
            "files": {os.path.relpath(f, ROOT) if f.startswith(ROOT) else f:
                      hashes[f] for f in files},
            "perennial HEAD": perennial_head,
            # the check's own variables (`MPC_ONLY` filters model-param's walk); Lean's own (but
            # the per-worktree LEAN_PATH, whose modules are hashed) may change what it loads
            "env": {k: v for k, v in sorted(os.environ.items())
                    if k.startswith((*env_prefixes, "LEAN")) and k != "LEAN_PATH"},
        }
        self.ilean_memo = {}
        self.locate_memo = {}

    def locate(self, mod):
        """The library directory holding `mod`'s build (its `.olean`), or None for the toolchain's."""
        if mod not in self.locate_memo:
            self.locate_memo[mod] = self._locate(mod)
        return self.locate_memo[mod]

    def _locate(self, mod):
        rel = os.path.join(*mod.split("."))
        for d in self.lean_path:
            if os.path.exists(os.path.join(d, rel + ".olean")):
                return os.path.join(d, rel)
        if mod.split(".")[0] in CORE_ROOTS and os.path.exists(os.path.join(self.core_lib, rel + ".olean")):
            return None
        raise NoCache(f"no .olean for {mod} on LEAN_PATH")

    def imports(self, base):
        """The modules `base`'s module imports (its `.ilean`'s `directImports`), and the SHA-256
        of the `.ilean` bytes they were read from."""
        if base not in self.ilean_memo:
            try:
                with open(base + ".ilean", "rb") as f:
                    data = f.read()
            except OSError as e:
                raise NoCache(f"cannot read {base}.ilean: {e}")
            self.ilean_memo[base] = (_ilean_imports(data, base), _sha_text(data))
        return self.ilean_memo[base]

    def closure(self, mods):
        """{module: its library directory} for every module `mods` import, transitively, but the
        toolchain's (in `core olean`)."""
        seen, bases, frontier = set(), {}, list(dict.fromkeys(mods))
        with concurrent.futures.ThreadPoolExecutor(16) as ex:
            while frontier:
                new = []
                for m in frontier:
                    if m in seen:
                        continue
                    seen.add(m)
                    b = self.locate(m)
                    if b is not None:
                        bases[m] = b
                        new.append(b)
                # the `.ilean`s of a level read in parallel (file reads and hashlib release the GIL)
                frontier = [i for imp, _ in ex.map(self.imports, new) for i in imp if i not in seen]
        return bases

    def keys(self, jobs):
        """[(key, number of modules in its import closure)] of every run `(argv, mods)` of `jobs`:
        the cache key of each, its closure's files hashed once for all."""
        closures = [self.closure(mods) for _, mods in jobs]
        allb = {b for c in closures for b in c.values()}
        hashes = self.hasher.hash_many([b + e for b in sorted(allb) for e in OLEAN_EXTS])
        for b in allb:
            if hashes[b + ".olean"] == "missing":
                raise NoCache(f"{b} has no .olean")
            # the imports followed are those of the `.ilean` hashed
            if hashes[b + ".ilean"].partition(":")[2] != self.ilean_memo[b][1]:
                raise NoCache(f"{b}.ilean changed while the key was computed")
        out = []
        for (argv, _), bases in zip(jobs, closures):
            closure = "\n".join(
                m + " " + " ".join(hashes[bases[m] + e] for e in OLEAN_EXTS)
                for m in sorted(bases))
            doc = dict(self.common, argv=argv, closure=_sha_text(closure))
            out.append((_sha_text(json.dumps(doc, sort_keys=True)), len(bases)))
        return out

    def key(self, argv, mods):
        """The run's cache key, and the number of modules in its import closure."""
        return self.keys([(argv, mods)])[0]


_DIRECT_IMPORTS = b'"directImports":'


def _ilean_imports(data, what):
    """The module names of an `.ilean`'s `directImports` (`[[name, isExported, isAll, isMeta],
    ...]`). Read from the key on without parsing the rest (the references are most of the file);
    the whole JSON when that fails or the key occurs more than once (a declaration of that name)."""
    imps = None
    if data.count(_DIRECT_IMPORTS) == 1:
        rest = data[data.index(_DIRECT_IMPORTS) + len(_DIRECT_IMPORTS):].lstrip()
        end = 2 if rest.startswith(b"[]") else rest.find(b"]]") + 2
        try:
            imps = json.loads(rest[:end]) if end >= 2 else None
        except ValueError:
            imps = None
    if imps is None:
        try:
            imps = json.loads(data).get("directImports")
        except (ValueError, AttributeError):
            imps = None
    if not (isinstance(imps, list) and all(isinstance(x, list) and x and isinstance(x[0], str) for x in imps)):
        raise NoCache(f"{what}.ilean has no directImports")
    return [x[0] for x in imps]


def cache_get(cache_dir, key, tag):
    try:
        with open(os.path.join(cache_dir, key + ".jsonl"), "rb") as f:
            head, _, body = f.read().partition(b"\n")
    except OSError:
        return None
    if head != b"#" + tag.encode() + b" " + _sha_text(body).encode():
        return None  # damaged: run again
    try:
        os.utime(os.path.join(cache_dir, key + ".jsonl"))  # recently used (`prune`)
    except OSError:
        pass
    return body


def cache_put(cache_dir, key, body, meta, tag):
    try:
        os.makedirs(cache_dir, exist_ok=True)
        with tempfile.NamedTemporaryFile("wb", dir=cache_dir, prefix=".tmp-", delete=False) as f:
            f.write(b"#" + tag.encode() + b" " + _sha_text(body).encode() + b"\n" + body)
        os.replace(f.name, os.path.join(cache_dir, key + ".jsonl"))
        with tempfile.NamedTemporaryFile("w", dir=cache_dir, prefix=".tmp-", delete=False) as f:
            json.dump(meta, f)
        os.replace(f.name, os.path.join(cache_dir, key + ".meta.json"))
    except OSError as e:
        print(f"{tag}: could not write the cache ({e})", file=sys.stderr)




def prune(cache_dir, max_bytes):
    """Remove the least recently used entries until the cache holds at most `max_bytes` (an entry
    read from the cache is touched)."""
    try:
        ents = []
        for f in os.listdir(cache_dir):
            if f.endswith(".jsonl"):
                p = os.path.join(cache_dir, f)
                st = os.stat(p)
                ents.append((st.st_mtime, st.st_size, p))
        total = sum(e[1] for e in ents)
        for _, size, p in sorted(ents):
            if total <= max_bytes:
                break
            for q in (p, p[:-len(".jsonl")] + ".meta.json"):
                try:
                    os.remove(q)
                except OSError:
                    pass
            total -= size
    except OSError:
        pass
