# The Go check of "More for a range inside a Txn" (kvscw, 2026-12-06)

Evidence for the change drafted in the kvscw lead's post to coordinator-E (`txn.responseOpIs` and
`opRespRel`, get arm, gain `sint.Z o.base.limit < 2^63-1 → more = (!o.base.countOnly && srvMore o sel)`,
`srvMore o l = decide (0 < limit ∧ limit < |l|)`).

`txnmore_test.go.txt` starts an embedded etcd at the pinned fork (`go.mod.txt`: examples/go.mod's
replaces, `a86c6b48653c`), writes `p/k0..p/k4` (values in reverse key order; `p/k1`, `p/k3`
rewritten, so mod revisions differ) and, for 13 option sets (sorted by key asc/desc, value, version,
mod and create revision; `MinModRev`, `MaxCreateRev` filters, alone and with a value sort; keys-only,
alone and value-sorted; count-only, alone and value-sorted) and limits `0, 1, 2, |sel|-1, |sel|,
|sel|+1, 1024`, compares:

1. `More` of the range inside a Txn, at depth 1, 2 and 3 (`Then(OpTxn(nil, [OpTxn(nil, [OpGet ..])]))`);
2. `More` of a top-level `Range` with the same options at the Txn's revision;
3. the model `!countOnly && 0 < limit && limit < |sel|`, `sel` the keys in range passing the
   revision filters (computed client-side from an unfiltered read).

Plus a range after a put in the same Txn (`Then(Put p/k5, Get p/ limit 5|6)`): `sel` is the
intermediate state's six keys.

Run (go1.27, from a copy of this directory with the `.txt` suffixes removed):

    GOFLAGS=-mod=mod go test -count=1 -v ./... 2>&1 | grep -v '^{"level"'

Result (`test-output.txt`): 275 cases, `More=true` in 94 (limit below the selection: default and
non-key sorts, filters, nested depths, after a put) and `More=false` in 181 (limit 0, limit ≥ the
selection, count-only at every limit); the Txn's `More`, the top-level `More` and the model agree in
all. PASS. (Also seen: `Count` is the unfiltered count, 5, under a revision filter; the model's `n`
is the same `rangeIn` count.)
