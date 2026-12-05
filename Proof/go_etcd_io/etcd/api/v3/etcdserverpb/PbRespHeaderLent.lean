/-
**A `*ResponseHeader` lent, not frozen** (#81 s8r, W-b, 2026-12-05; coordinator-E #81 7430111726):
what the server holds of a reply's header between its allocation and the gRPC layer's `header.fill`
(`api/v3rpc/header.go:57-60`, which writes the four ids): the four ids at the fraction `dqI`, the
`Revision` at `dqR` (the server persists it once written: `↦□`), the hidden fields' invariant
`pbMsg`, the unknown fields valid. `proto.Size` of the reply may walk it
(`ResponseHeader.PbModelSize.specLent`): it reads the five fields and stores the size cache, under
`pbCacheSt_store_lent` (the flag is not set: the fields are not frozen).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutResponse
public import Proof.google_golang_org.protobuf.proto.PbCacheLent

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

/-- **A `*ResponseHeader`'s fields at their own fractions**: the four ids at `dqI`, `Revision` at
`dqR`. -/
def hdrFieldsQ (l : Loc) (dqI dqR : DFrac) (c : HdrC) : IProp GF :=
  iprop(l.[etcdserverpb.ResponseHeader, go!"ClusterId"] ↦{dqI} c.clusterId ∗
    l.[etcdserverpb.ResponseHeader, go!"MemberId"] ↦{dqI} c.memberId ∗
    l.[etcdserverpb.ResponseHeader, go!"Revision"] ↦{dqR} c.revision ∗
    l.[etcdserverpb.ResponseHeader, go!"RaftTerm"] ↦{dqI} c.raftTerm ∗
    l.[etcdserverpb.ResponseHeader, go!"LeaderId"] ↦{dqI} c.leaderId)

/-- **A lent `*ResponseHeader` holding `c`** (see the file header). -/
def hdrLent (l : Loc) (dqI dqR : DFrac) (c : HdrC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ hdrFieldsQ l dqI dqR c ∗ pbMsg etcdserverpb.ResponseHeader l c.uf ∗
    ⌜ufWire respHeaderSchema c.uf⌝)

open Iris.ProofMode in
/-- **The frozen cells of a lent header have its size** (`pbCacheSt_store_lent`'s premise). -/
theorem hdrFieldsQ_cells (l : Loc) (dqI dqR : DFrac) (c : HdrC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.ResponseHeader l c.uf n ⊢
      hdrFieldsQ l dqI dqR c -∗ hdrFieldsQ l dqI dqR c ∗ ⌜n = hdrSize c⌝ := by
  rw [pbCells_respHeader]
  unfold hdrFieldsQ hdrCells hdrFields
  iintro ⟨%c', ⟨#H1', #H2', #H3', #H4', #H5'⟩, %hc'⟩ ⟨H1, H2, H3, H4, H5⟩
  icombine H1 H1' gives %h1
  icombine H2 H2' gives %h2
  icombine H3 H3' gives %h3
  icombine H4 H4' gives %h4
  icombine H5 H5' gives %h5
  iframe H1 H2 H3 H4 H5
  ipureintro
  rw [← hc'.2]
  unfold hdrSize
  simp only [h1, h2, h3, h4, h5, hc'.1]


/-- A lent `ResponseHeader` at `p`, or nil (a parent's `Header` field). -/
def optHdrLent (p : Loc) (dqI dqR : DFrac) : Option HdrC → IProp GF
  | none => iprop(⌜p = null⌝)
  | some h => hdrLent p dqI dqR h

open Iris.ProofMode in
/-- **A parent's frozen cells agree with its lent header** (`optHdrFz`, what a parent's `pbCells`
holds of its `Header`): the header they froze is the lent one's content. -/
theorem optHdrLent_agree (p : Loc) (dqI dqR : DFrac) (o o' : Option HdrC) :
    optHdrFz (GF := GF) p o' ⊢ optHdrLent p dqI dqR o -∗ optHdrLent p dqI dqR o ∗ ⌜o' = o⌝ := by
  cases o <;> cases o' <;> simp only [optHdrLent, optHdrFz]
  · iintro _ H; iframe H; try ipureintro
  · unfold hdrFz; iintro ⟨%h', -⟩ %h; exact absurd h h'
  · unfold hdrLent; iintro %h ⟨%h', -⟩; exact absurd h h'
  · rename_i c1 c2
    unfold hdrFz hdrLent
    iintro ⟨-, #Hc, %us', #HU', #HUs'⟩ ⟨%Hp, Hf, #Hpb, %Huf⟩
    ihave #Hpb' := Hpb
    iunfold pbMsg at Hpb'
    icases Hpb' with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
    unfold hdrCells hdrFields
    icases Hc with ⟨#H1', #H2', #H3', #H4', #H5'⟩
    unfold hdrFieldsQ
    icases Hf with ⟨H1, H2, H3, H4, H5⟩
    icombine H1 H1' gives %h1
    icombine H2 H2' gives %h2
    icombine H3 H3' gives %h3
    icombine H4 H4' gives %h4
    icombine H5 H5' gives %h5
    ihave %hu := typedPointsto_agree_wand _ _ _ _ _ $$ HU HU'
    subst hu
    ihave %hu := ownSlice_agree _ _ _ _ _ $$ HUs HUs'
    iframe H1 H2 H3 H4 H5 Hpb
    ipureintro
    rcases c1 with ⟨_, _, _, _, _, _⟩
    rcases c2 with ⟨_, _, _, _, _, _⟩
    simp_all

end defs

end EtcdPb

end EtcdGrove
end Perennial
