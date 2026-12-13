/- Lean-first (no Rocq counterpart).

**K1's `Conf`: the membership a restart reads back** (B8's `confOf`, the membership row; coordinator's ruling,
2026-12-11, ledger "K1's `Data` drops what the restart reads back from the backend"). The restart's `cl.Recover`
(`bootstrap.go:514` → `cluster.go:256-260` `UnsafeLoad`) reads three buckets of the backend and nothing else of the
membership: `members` (each member's JSON under its hex id: `MustReadMembersFromBackend`, `schema/membership.go:91-106`),
`members_removed` (`:111-115`) and `cluster` (the cluster version, `ClusterVersionFromBackend`, `:190-206`; the
downgrade record, `DowngradeInfoFromBackend`, `:210-...`). Not the meta bucket's `ConfState`
(`UnsafeConfStateFromBackend`, read only by `etcdutl`).

* `MemConf`: those three buckets' contents, as stored (the reader decodes them; K1 needs only that two backends with
  the same buckets restart to the same membership).
* `memConfOf D`: the reader over a backend (kveq's `dataOfR` takes it as `confOf`).
* `memConfAt boot A`: the membership the committed prefix `A` leaves, the three buckets of the server's existing
  log-derived model `restModel` (`InvRest.lean:396`: the boot log's members in memory, each committed entry's
  `ccRest`/`restAfter`, every entry applied to the backend, `c0 = 0`), the entries at their positions (`withIdx`).

**Against K1's `confAt` as documented** (`Model/Base.lean`, `Params.confAt`: raft's ConfState, which `Img` allows at
`ci` or `ci+1`): they disagree, see the ledger entry; with `confAt := memConfAt boot` the members buckets are exact at
`ci` (each membership write, `MustSaveMemberToBackend`/`MustDeleteMemberFromBackend`/`MustSaveClusterVersionToBackend`,
takes `LockInsideApply`, whose post-lock hook moves `ci` in the same session), so `Img`'s `ci+1` arm is not needed for
them; `memConfAt` agrees with Go only under `clusterVerLogOk` (`restModel` writes no `DowngradeInfoSet`, which Go
stores in `cluster`).

Defs tier: definitions and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCfgView

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open go_etcd_io.raft.v3

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The membership a restart reads back** (see the module docstring): the `members`, `members_removed` and `cluster`
buckets' contents (an absent bucket as empty, as `UnsafeForEach`/`UnsafeRange` read it). -/
structure MemConf where
  members : backend.BktData
  removed : backend.BktData
  cluster : backend.BktData
  deriving Inhabited

/-- **The reader** (`cl.Recover`'s `UnsafeLoad`, `cluster.go:256-260`): a backend's three membership buckets. -/
def memConfOf (D : backend.Data) : MemConf :=
  ⟨backend.bktOf D go!"members", backend.bktOf D go!"members_removed", backend.bktOf D go!"cluster"⟩

/-- **The membership after the committed prefix `A`** (see the module docstring): the membership buckets of
`restModel` at `A`, its entries at their positions from index 1, every one applied to the backend (`c0 = 0`). -/
def memConfAt (boot : List EntryM) (A : List LogEntry) : MemConf :=
  memConfOf (restModel (W64 0) boot (withIdx A)).bk

/-- Backends that agree on the membership buckets (`membership.clusterBkts`) restart to the same membership. -/
theorem memConfOf_congr {D D' : backend.Data} (h : ∀ n, membership.clusterBkts n → D.lookup n = D'.lookup n) :
    memConfOf D = memConfOf D' := by
  simp only [memConfOf, backend.bktOf]
  rw [h _ (Or.inl (Or.inl rfl)), h _ (Or.inl (Or.inr rfl)), h _ (Or.inr rfl)]

/-- Before any entry, the buckets `NewServer`'s constructors leave (`restBootBk`): all three empty. -/
theorem memConfAt_nil (boot : List EntryM) : memConfAt boot [] = ⟨∅, ∅, ∅⟩ := by
  simp only [memConfAt, withIdx, List.mapIdx_nil, restModel, List.foldl_nil, restBoot, memConfOf,
    backend.bktOf, restBootBk]
  congr 1 <;> simp [GMap.lookup_insert]

end pure

end Skel
end etcd_dist
end EtcdGrove
end Perennial
