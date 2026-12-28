---
upstream: none
checked: 2026-12-28
links: []
blocks-proof: no
---

# k8s apiserver cacher: `Cacher.Watch` uses the time of `ctx.Deadline()` without its `ok`

`Cacher.Watch` (`k8s.io/apiserver` `9c4ec15b8038`, `pkg/storage/cacher/cacher.go:561`) reads
`deadline, _ := ctx.Deadline()` and takes the zero time to mean "no deadline" (its comment, and
`cacheWatcher.nextBookmarkTime`, `cache_watcher.go:256`, which tests `c.deadline.IsZero()`). Go's
`context.Context` promises only `ok == false` for a context with no deadline, not the zero time. With a
context that returns another time and `false` (etcd's `valCtx` returns `time.Unix(0, 0)`,
`client/v3/watch.go:271,277`), `nextBookmarkTime` takes the watch to be past its deadline and answers
`false`: the watcher is not scheduled for periodic bookmarks.

**Why not an issue:** no caller passes such a context. The API server's watch handlers pass contexts made
from net/http's request context by the standard library's constructors, which return the zero time. Upstream
not searched. Found by code reading (every caller of `Deadline()` in the libraries the axioms model,
`notes/axiom-review/valctx-deadline.md`).

## Proof

no: `Cacher.Watch` and `newCacheWatcher` have no spec here and no axiom covers them. A spec would have to
ask that a context with no deadline returns the zero time.
