/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRowsR.lean` (link-holes, 2026-12-12;
`notes/specs-only/ledger.md`, "rowsR: …"): the recovered cluster's members are the directory's, `membersDirOk mem ps
dir` (the developer invariant I-M), from `idsSorted mem ps`, the members' URLs and `memIdsOk mem`; the
separation-logic part is a frame. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterRowsR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **`membersDirOk` from `MemberIDs()`' answer, the URLs and the keys** (pure): the ids `ps` ascending and exactly
`mem`'s keys (`idsSorted`), every member under its own id (`memIdsOk`), each with `dir`'s URLs. -/
theorem membersDirOk_of_idsSorted (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (hs : membership.idsSorted mem ps) (hid : membership.memIdsOk mem)
    (hdir : ∀ f ∈ ps, (mem.lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    membersDirOk mem ps dir := by
  obtain ⟨-, hkeys, hlt⟩ := hs
  refine ⟨hlt.imp (fun h => ?_), hkeys, fun k mm hk => ⟨hid k mm hk, ?_⟩⟩
  · have := h
    simp only [uint.Z]
    omega
  · have hkp : k ∈ ps := (hkeys k).2 (by rw [hk]; rfl)
    have := hdir k hkp
    change (mem !! k).map apply.MemberM.peerURLs = some (dir k) at this
    rw [hk] at this
    simpa using this

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootClusterRowsR.wp_proof : bootClusterRowsR.spec (GF := GF) (hG := hG) := by
  intro c cid mem ps dir hs hid hdir
  iintro ⟨-, -, Hcm⟩
  iframe Hcm
  ipureintro
  exact membersDirOk_of_idsSorted mem ps dir hs hid hdir

end proof

end EtcdGrove
end Perennial
