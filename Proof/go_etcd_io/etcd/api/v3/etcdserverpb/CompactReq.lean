/-
A compaction request's points-to, `compactReqIs`: what the auto-compactor builds
(`&pb.CompactionRequest{Revision: r}`) and the server's `Compact` takes. Here, with the request type,
so that neither the compactor nor the server depends on the other's definitions (the spec-first
pilot's freeze, 2026-10-27; it was the compactor's, `v3compactor.compactReqIs`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A non-physical compaction request at revision `r`: the codec's owned message (the proposal hands it to
`proto.Marshal`, which reads its unknown fields and writes its size cache). -/
def compactReqIs (p : Loc) (r : Int) : IProp GF :=
  iprop(∃ c : EtcdPb.CompactReqC, EtcdPb.compactReqOwnC p c ∗ ⌜sint.Z c.revision = r ∧ c.physical = false⌝)

/-- A client's literal (no unknown fields) with that revision, not physical. -/
theorem compactReqIs_of_nil (p : Loc) (v : etcdserverpb.CompactionRequest) (r : Int)
    (h : sint.Z v.Revision' = r ∧ v.Physical' = false) (hu : v.unknownFields' = slice.nil) :
    p ↦ v ⊢ compactReqIs (GF := GF) p r := by
  unfold compactReqIs
  iintro H
  ihave Hn := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  iexists ⟨v.Revision', v.Physical', []⟩
  isplitl
  · iapply EtcdPb.compactReqOwnC_intro p v (DFrac.own 1) [] (ufWire_nil _)
    rw [hu]
    iframe H Hn
  · ipureintro; exact h

end defs

end EtcdGrove
end Perennial
