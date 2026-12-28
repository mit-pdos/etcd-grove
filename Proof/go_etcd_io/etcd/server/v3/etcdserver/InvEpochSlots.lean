/-
**Slots of a resource that a request borrows for a share of the live flag, all back at the stop** (#102 item 6,
2026-12-24; the online Snapshot). Lean-first (no Rocq counterpart).

`Maintenance.Snapshot` reads the backend with a share of its open token (`server/etcdserver/api/v3rpc/maintenance.go`).
`Cleanup` needs the whole token at `be.Close()`, and there has the whole live flag: a member that serves gRPC never
stops (`srvVerPool`), and one that stops lent no share that did not come back (`srvLent_collect`). The slots are
therefore lent against a share of the flag:

* `epochLend γlv`: a request's share of the server's live flag at `false` (`srvVerPool`'s);
* `isEpochSlots γlv γ R` (persistent): `epochSlotN` copies of `R`; a reader leaves its `epochLend` for one
  (`epochSlots_borrow`) and gets it back for the copy (`epochSlots_giveBack`);
* `epochRight γ`: the right to take the copies back, once (`epochSlots_close`), with the live flag at `true` for good:
  no reader's share is then left inside, so every copy is there.

The number of slots is not a bound on requests: two halves of the flag make at most `epochSlotN` shares, so a reader
that holds one always finds a copy (`epochLend_bound`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvReqRd

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The slots: as many as the live flag has shares of a request's size. -/
def epochSlotN : Nat := srvReqRdN + srvReqRdN

theorem epochSlotN_pos : 0 < epochSlotN := by
  have := srvReqRdN_pos
  unfold epochSlotN; omega

/-- The slots' ghost names: the count of the copies out, and the right to close. -/
structure EpochNames where
  ln : GName
  cl : GName

def epochSlotsN : Namespace := nroot .@ "srvEpochSlots"

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- A request's share of the live flag. -/
def epochLend (γlv : GName) : IProp GF := dghostVar γlv (DFrac.own lvPoolShare) false

/-- The right to take the copies back. -/
def epochRight (γ : EpochNames) : IProp GF := dghostVar γ.cl (DFrac.own 1) true

/-- `m` copies out, each against a share of the flag; or all taken back, the flag `true` for good. -/
def epochInv (γlv : GName) (γ : EpochNames) (R : IProp GF) : IProp GF :=
  iprop((∃ m : Nat, ⌜m ≤ epochSlotN⌝ ∗ ownTokAuth γ.ln m ∗
      ([∗list] _x ∈ List.replicate m (), epochLend γlv) ∗
      [∗list] _x ∈ List.replicate (epochSlotN - m) (), R) ∨
    dghostVar γlv DFrac.discard true ∗ ownTokAuth γ.ln 0 ∗ epochRight γ)

/-- **`epochSlotN` copies of `R`**, lent to the requests (persistent). -/
def isEpochSlots (γlv : GName) (γ : EpochNames) (R : IProp GF) : IProp GF :=
  inv epochSlotsN (epochInv γlv γ R)

instance isEpochSlots_persistent (γlv : GName) (γ : EpochNames) (R : IProp GF) :
    Persistent (isEpochSlots (GF := GF) γlv γ R) := by
  unfold isEpochSlots; infer_instance

instance epochLend_timeless (γlv : GName) : Timeless (epochLend (GF := GF) γlv) := by
  unfold epochLend; infer_instance

instance epochInv_timeless (γlv : GName) (γ : EpochNames) (R : IProp GF) [Timeless R] :
    Timeless (epochInv (GF := GF) γlv γ R) := by
  unfold epochInv epochRight; infer_instance

/-- A flag at `true` for good leaves no share at `false`. -/
theorem epochLend_dead (γlv : GName) :
    dghostVar γlv DFrac.discard true ∗ epochLend (GF := GF) γlv ⊢ False := by
  iintro ⟨#Hd, Hl⟩
  iunfold epochLend at Hl
  ihave %h := dghostVar_agree γlv _ _ _ _ $$ Hl Hd
  cases h

/-- A half of the flag from the requests' number of shares. -/
theorem epochLend_half (γlv : GName) :
    ([∗list] _x ∈ List.replicate srvReqRdN (), epochLend (GF := GF) γlv) ⊢
      dghostVar γlv (DFrac.own (1 : Qp).half) false := by
  have hj := replicate_fractional_join (fun q => dghostVar (GF := GF) γlv (DFrac.own q) false)
    (1 : Qp).half srvReqRdN srvReqRdN_pos
  iintro H
  iapply hj
  iExactEq H; rfl

/-- A reader's share beside `m` others: `m` is below the number of slots. -/
theorem epochLend_bound (γlv : GName) (m : Nat) :
    ([∗list] _x ∈ List.replicate m (), epochLend (GF := GF) γlv) ∗ epochLend γlv ⊢ ⌜m < epochSlotN⌝ := by
  by_cases h : m < epochSlotN
  · iintro -; ipureintro; exact h
  iintro ⟨H, Hl⟩
  iexfalso
  icases replicate_takeN _ srvReqRdN m (by unfold epochSlotN at h; omega) $$ H with ⟨H1, H⟩
  icases replicate_takeN _ srvReqRdN (m - srvReqRdN) (by unfold epochSlotN at h; omega) $$ H with ⟨H2, -⟩
  ihave H1 := epochLend_half γlv $$ H1
  ihave H2 := epochLend_half γlv $$ H2
  ihave H := (dgFalse_split γlv (1 : Qp).half (1 : Qp).half).2 $$ [H1 H2]
  · iframe H1 H2
  rw [Qp.half_add_half]
  iunfold epochLend at Hl
  icombine H Hl gives %hv
  exact absurd hv.1 (dfrac_own_one_op_invalid _)

/-- **The slots made**, with the right to take them back. -/
theorem epochSlots_init (γlv : GName) (R : IProp GF) (Em : CoPset) :
    ([∗list] _x ∈ List.replicate epochSlotN (), R) ⊢
      |={Em}=> ∃ γ : EpochNames, isEpochSlots γlv γ R ∗ epochRight γ := by
  iintro HR
  imod (ownTokAuth_alloc (GF := GF)) with ⟨%γln, Hln⟩
  imod (dghostVar_alloc (GF := GF) true) with ⟨%γcl, Hcl⟩
  imod inv_alloc epochSlotsN Em (epochInv (GF := GF) γlv ⟨γln, γcl⟩ R) $$ [Hln HR] with #Hinv
  · inext
    iunfold epochInv
    ileft
    iexists 0
    rw [Nat.sub_zero, List.replicate_zero]
    iframe Hln
    isplitr
    · ipureintro; exact Nat.zero_le _
    isplitr
    · iapply BigSepL.bigSepL_nil.2; itrivial
    iexact HR
  imodintro
  iexists ⟨γln, γcl⟩
  isplitr
  · iunfold isEpochSlots; iexact Hinv
  iunfold epochRight; iexact Hcl

/-- **A request takes a copy**, leaving its share of the flag. -/
theorem epochSlots_borrow (γlv : GName) (γ : EpochNames) (R : IProp GF) [Timeless R] :
    isEpochSlots γlv γ R ∗ epochLend (GF := GF) γlv ⊢ |={⊤}=> R ∗ ownToks γ.ln 1 := by
  iintro ⟨#Hinv, Hl⟩
  iunfold isEpochSlots at Hinv
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold epochInv at Hi
  icases Hi with (⟨%m, -, Hln, Hls, HR⟩ | ⟨#Hd, -, -⟩)
  rotate_left
  · iexfalso; iapply epochLend_dead γlv; iframe Hd Hl
  ihave %hlt := epochLend_bound γlv m $$ [Hls Hl]
  · isplitl [Hls]; · iexact Hls
    iexact Hl
  obtain ⟨k, hk⟩ : ∃ k, epochSlotN - m = k + 1 := ⟨epochSlotN - m - 1, by omega⟩
  have hk' : epochSlotN - (m + 1) = k := by omega
  rw [hk, List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ HR with ⟨HR1, HR⟩
  imod ownTokAuth_S γ.ln m $$ Hln with ⟨Hln, Ht⟩
  imod Hclose $$ [Hln Hls Hl HR] with -
  · inext
    iunfold epochInv
    ileft
    iexists m + 1
    rw [hk', List.replicate_succ]
    iframe Hln
    isplitr
    · ipureintro; omega
    isplitl [Hls Hl]
    · iapply BigSepL.bigSepL_cons.2
      isplitl [Hl]; · iexact Hl
      iexact Hls
    iexact HR
  imodintro
  iframe HR1 Ht

/-- **The copy given back**, for the share of the flag. -/
theorem epochSlots_giveBack (γlv : GName) (γ : EpochNames) (R : IProp GF) [Timeless R] :
    isEpochSlots γlv γ R ∗ R ∗ ownToks γ.ln 1 ⊢ |={⊤}=> epochLend (GF := GF) γlv := by
  iintro ⟨#Hinv, HR1, Ht⟩
  iunfold isEpochSlots at Hinv
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold epochInv at Hi
  icases Hi with (⟨%m, %hm, Hln, Hls, HR⟩ | ⟨-, Hln, -⟩)
  rotate_left
  · icombine Hln Ht gives %h0
    exfalso; omega
  icombine Hln Ht gives %h1
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  imod ownTokAuth_delete_S γ.ln m $$ Hln Ht with Hln
  rw [List.replicate_succ]
  icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨Hl, Hls⟩
  imod Hclose $$ [Hln Hls HR HR1] with -
  · inext
    iunfold epochInv
    ileft
    iexists m
    have hk : epochSlotN - m = (epochSlotN - (m + 1)) + 1 := by omega
    rw [hk, List.replicate_succ]
    iframe Hln
    isplitr
    · ipureintro; omega
    isplitl [Hls]; · iexact Hls
    iapply BigSepL.bigSepL_cons.2
    isplitl [HR1]; · iexact HR1
    iexact HR
  imodintro
  iexact Hl

/-- **Every copy back at the stop**: the live flag `true` for good, so no share is lent. -/
theorem epochSlots_close (γlv : GName) (γ : EpochNames) (R : IProp GF) [Timeless R] :
    isEpochSlots γlv γ R ∗ epochRight γ ∗ dghostVar γlv DFrac.discard true ⊢
      |={⊤}=> [∗list] _x ∈ List.replicate epochSlotN (), R := by
  iintro ⟨#Hinv, Hr, #Hd⟩
  iunfold isEpochSlots at Hinv
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold epochInv at Hi
  icases Hi with (⟨%m, -, Hln, Hls, HR⟩ | ⟨-, -, Hr'⟩)
  rotate_left
  · iexfalso
    iunfold epochRight at Hr Hr'
    icombine Hr Hr' gives %hv
    exact absurd hv.1 (dfrac_own_one_op_invalid _)
  cases m with
  | succ m =>
    rw [List.replicate_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hls with ⟨Hl, -⟩
    iexfalso; iapply epochLend_dead γlv; iframe Hd Hl
  | zero =>
    imod Hclose $$ [Hln Hr] with -
    · inext
      iunfold epochInv
      iright
      iframe Hd Hln Hr
    imodintro
    rw [Nat.sub_zero]
    iexact HR

end defs

end EtcdGrove
end Perennial
