/-
**A `PutRequest` while it is decoded or merged into** (#37 S4.1): `putReqDecSt l c`, a `*PutRequest` at
`l` holding `c`, owned whole (the key's, value's and unknown fields' bytes at `1`, the unknown fields
with their capacity, so that they can be appended to): what `PbModelDecodeField`, `PbModelDecode` and
`PbModelMergeFrom` keep; `putReqDecSt_own` makes it the owned (decoded) object `putReqOwnC`
(`PbPutRequest.lean`), `putReqDecSt_any` any owned object.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*PutRequest` at `l` holding `c` while it is decoded**, owned whole. -/
def putReqDecSt (l : Loc) (c : PutReqC) : IProp GF :=
  iprop(∃ v : etcdserverpb.PutRequest,
    l ↦ v ∗ v.Key' ↦* c.key ∗ v.Value' ↦* c.value ∗
    ⌜v.Lease' = c.lease ∧ v.PrevKv' = c.prevKv ∧ v.IgnoreValue' = c.ignoreValue ∧
      v.IgnoreLease' = c.ignoreLease⌝ ∗
    v.unknownFields' ↦* c.uf ∗ ownSliceCap w8 v.unknownFields' (DFrac.own 1))

open Iris.ProofMode in
/-- **The decoded message is the owned object** (its unknown fields valid). -/
theorem putReqDecSt_own (l : Loc) (c : PutReqC) (hu : ufWire putReqSchema c.uf) :
    putReqDecSt (GF := GF) l c ⊢ putReqOwnC l c := by
  unfold putReqDecSt putReqOwnC putReqOwnAt putReqOwnV
  iintro ⟨%v, Hl, Hk, Hv, %Hs, Hu, -⟩
  iexists v.sizeCache', v
  iframe Hl
  isplitl
  · isplitl [Hk]
    · iexists (DFrac.own 1); iexact Hk
    isplitl [Hv]
    · iexists (DFrac.own 1); iexact Hv
    isplitl [Hu]
    · iexists (DFrac.own 1); iexact Hu
    ipureintro; exact ⟨Hs.1, Hs.2.1, Hs.2.2.1, Hs.2.2.2, hu⟩
  · ipureintro; rfl

open Iris.ProofMode in
theorem putReqDecSt_any (l : Loc) (c : PutReqC) : putReqDecSt (GF := GF) l c ⊢ putReqAny l := by
  unfold putReqDecSt putReqAny
  iintro ⟨%v, Hl, -⟩
  iexists v; iexact Hl

end defs

end EtcdPb
end EtcdGrove
end Perennial
