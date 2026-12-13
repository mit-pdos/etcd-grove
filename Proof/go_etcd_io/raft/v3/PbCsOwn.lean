/-
**A `*raftpb.ConfState` owned whole, its hidden fields included** (2026-12-12, pbfrac; ledger 2026-12-12,
"`wal.WAL.SaveSnapshot.spec` ... route O"): `csOwnP p c sc`, `csPtsCC p 1 c` (`PbContentOwn.lean`) with the
protobuf invariant `pbMsg` replaced by the hidden fields' own points-tos (`state`, `sizeCache` holding `sc`,
`unknownFields` and its bytes), so that the owner knows its size cache: what an owned message holding the conf
state as a sub-message (walpb's `Snapshot`, `pbSnapO`) needs for a cached `PbModelSize` of it, which reads that
cache (`ConfState__PbModelSize.lean`'s `specOwned`). Its laws: from the decoded struct (`csOwnP_of_struct`), and
to raft's `csPtsCC` at `1` by allocating the invariant (`csOwnP_csPtsCC`, once, for good).
-/
module

public import Proof.go_etcd_io.raft.v3.PbContentOwn
public import Proof.go_etcd_io.raft.v3.InvPbCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A `*ConfState` owned whole, holding exactly `c`, its size cache `sc`** (see the file header). -/
def csOwnP (p : Loc) (c : CSC) (sc : w32) : IProp GF :=
  iprop(∃ (st : google_golang_org.protobuf.internal.impl.MessageState) (sv sl so sn us : GoSlice) (pa : Loc),
    ⌜p ≠ null⌝ ∗
    p.[raftpb.ConfState, go!"state"] ↦ st ∗
    p.[raftpb.ConfState, go!"Voters"] ↦ sv ∗ sv ↦* c.voters ∗
    p.[raftpb.ConfState, go!"Learners"] ↦ sl ∗ sl ↦* c.learners ∗
    p.[raftpb.ConfState, go!"VotersOutgoing"] ↦ so ∗ so ↦* c.votersOutgoing ∗
    p.[raftpb.ConfState, go!"LearnersNext"] ↦ sn ∗ sn ↦* c.learnersNext ∗
    p.[raftpb.ConfState, go!"AutoLeave"] ↦ pa ∗ optCell pa c.autoLeave ∗
    p.[raftpb.ConfState, go!"unknownFields"] ↦ us ∗ us ↦* c.uf ∗
    p.[raftpb.ConfState, go!"sizeCache"] ↦ sc ∗
    ⌜ufWire csSchema c.uf⌝)

open Iris.ProofMode in
/-- An owned conf state is not nil. -/
theorem csOwnP_ne (p : Loc) (c : CSC) (sc : w32) :
    csOwnP (GF := GF) p c sc ⊢ ⌜p ≠ null⌝ := by
  unfold csOwnP
  iintro ⟨%st, %sv, %sl, %so, %sn, %us, %pa, %H, -⟩
  ipureintro; exact H

open Iris.ProofMode in
/-- An owned conf state's unknown fields are valid at `csSchema`. -/
theorem csOwnP_uf (p : Loc) (c : CSC) (sc : w32) :
    csOwnP (GF := GF) p c sc ⊢ ⌜ufWire csSchema c.uf⌝ := by
  unfold csOwnP
  iintro ⟨%st, %sv, %sl, %so, %sn, %us, %pa, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, %H⟩
  ipureintro; exact H

open Iris.ProofMode in
/-- **The decoded struct is an owned conf state** (its fields split). -/
theorem csOwnP_of_struct (p : Loc) (v : raftpb.ConfState) (c : CSC) :
    (p ↦ v ∗ v.Voters' ↦* c.voters ∗ v.Learners' ↦* c.learners ∗
      v.VotersOutgoing' ↦* c.votersOutgoing ∗ v.LearnersNext' ↦* c.learnersNext ∗
      optCell v.AutoLeave' c.autoLeave ∗ v.unknownFields' ↦* c.uf ∗ ⌜ufWire csSchema c.uf⌝ : IProp GF) ⊢
      csOwnP p c v.sizeCache' := by
  iintro ⟨Hl, Hv, HL, HO, HN, HA, HU, %Hu⟩
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hl
  rcases v with ⟨st, sv, sl, so, sn, pa, us, sc⟩
  iStructNamed Hl
  unfold csOwnP
  iexists st, sv, sl, so, sn, us, pa
  iframe
  ipureintro; exact ⟨Hn, Hu⟩

open Iris.ProofMode in
/-- **An owned conf state made raft's `csPtsCC` at `1`**: its hidden fields put in the protobuf
invariant (`pbMsg_alloc`, the size cache's flag unset), for good. -/
theorem csOwnP_csPtsCC (p : Loc) (c : CSC) (sc : w32) (E : CoPset) :
    csOwnP (GF := GF) p c sc ⊢ |={E}=> csPtsCC p (DFrac.own 1) c false := by
  unfold csOwnP csPtsCC
  iintro ⟨%st, %sv, %sl, %so, %sn, %us, %pa, %Hn, Hst, HV, Hv, HL, Hl, HO, Ho, HN, Hnn, HA, HAc, HU, HUs,
    Hsc, %Hu⟩
  imod pbMsg_alloc raftpb.ConfState p st sc us c.uf E
    (by rw [show PbGoType.goTy raftpb.ConfState = raftpb.ConfState.ty from rfl, pbSchemaOf_confState]
        exact Hu) $$ [Hst Hsc HU HUs] with #Hpb
  · iframe
  imodintro
  iexists sv, sl, so, sn, pa
  iframe
  isplitr
  · ipureintro; exact Hn
  isplitr
  · ipureintro; intro h; cases h
  iexact Hpb

end defs

end EtcdGrove
end Perennial
