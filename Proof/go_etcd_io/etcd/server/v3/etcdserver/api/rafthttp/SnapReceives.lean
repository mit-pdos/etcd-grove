/-
**The transport's running snapshot receives** (`snapshotReceives`, `transport.go`; etcd's fix of the in-process
restart race, 2026-12-28): the wait group of the receives, and the tracker's predicates. Lean-first.

* `recvTick γv`: one of the tickets a receive takes while it runs. There are `recvTicks` of them (one with each reader's
  token of the transport's lock, `transportTok`), which bounds the wait group's counter.
* the join (`recvAdder`, `recvDone`): Perennial's `sync.tokJoin` with the tickets in the place of thread tokens.
* `snapRecvOk s γv γf Sh q0` (persistent): the tracker at `s`, sharing out `Sh q0`. A receive gets a share of it from
  `begin` and gives it back with the function `begin` returns; `stop`, with the one right to stop (`recvStop γf`),
  returns all of it: after it no receive holds a share.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.net.http.AxiomsCore
public import Perennial.Proof.sync.WaitGroupJoin
public import Perennial.Proof.sync.Results

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode sync go_etcd_io.etcd.server.v3.etcdserver.api

def recvWgN : Namespace := nroot.@"rafthttp_snap_receives"

/-- The number of tickets: one for each reader the transport's lock admits. -/
def recvTicks : Nat := Int.toNat sync.rwmutex.actualMaxReaders

theorem recvTicks_lt : recvTicks < 2 ^ 31 := by
  unfold recvTicks; rw [sync.rwmutex.actualMaxReaders_unseal]; decide

structure RecvJoinNames where
  wgGn : WaitGroupNames
  apGn : GName
  ndGn : GName
  depGn : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A receive's ticket** (exclusive). -/
def recvTick (γv : GName) : IProp GF := ownToks γv 1

/-- The body of the join's invariant: the counter is the receives added and not done, each with its ticket. -/
def recvJoinInv (γ : RecvJoinNames) (γv : GName) : IProp GF :=
  iprop(∃ (ctr : w32) (added done j : Nat) (Pdone : IProp GF),
    ownWaitGroup γ.wgGn ctr ∗
    ownTokAuthDfrac γ.ndGn (DFrac.own (1 : Qp).half) added ∗ ownToks γ.ndGn done ∗
    ownApropFrag γ.apGn Pdone done ∗ Pdone ∗
    ownToks γv j ∗ ownTokAuth γ.depGn j ∗ ownTokAuth γv recvTicks ∗
    ⌜0 ≤ sint.Z ctr ∧ sint.Z ctr = (added : Int) - done ∧ (added : Int) - done = j⌝)

/-- The join's wait group and invariant (persistent). -/
def isRecvJoin (γv : GName) (wg : Loc) (γ : RecvJoinNames) : IProp GF :=
  iprop(isWaitGroup wg γ.wgGn (recvWgN.@"wg") ∗ inv (recvWgN.@"inv") (recvJoinInv γ γv))

instance isRecvJoin_persistent (γv : GName) (wg : Loc) (γ : RecvJoinNames) :
    Persistent (isRecvJoin (GF := GF) γv wg γ) := by
  unfold isRecvJoin; infer_instance

/-- **Permission to call `Add` or `Wait`** (`n` added since the last `Wait`), which gives `P`. -/
def recvAdder (γv : GName) (wg : Loc) (n : Nat) (P : IProp GF) : IProp GF :=
  iprop(∃ (γ : RecvJoinNames) (P' : IProp GF),
    ownWaitGroupWaiters γ.wgGn 0 ∗ ownApropAuth γ.apGn P' n ∗
    ownTokAuthDfrac γ.ndGn (DFrac.own (1 : Qp).half) n ∗ (P' -∗ P) ∗ isRecvJoin γv wg γ)

/-- **Permission to call `Done` with `P`**. -/
def recvDone (γv : GName) (wg : Loc) (P : IProp GF) : IProp GF :=
  iprop(∃ γ : RecvJoinNames,
    ownAprop γ.apGn P ∗ ownToks γ.ndGn 1 ∗ ownToks γ.depGn 1 ∗ isRecvJoin γv wg γ)

/-- **The one right to stop the receives** (exclusive): not stopped yet. -/
def recvStop (γf : GName) : IProp GF := ghostVar γf (1 : Qp).half false

/-- What `running` holds: `nil` until the first receive; then a map at a fixed address, its keys controllers of the
server's writers. -/
def recvRunning (s : Loc) : IProp GF :=
  iprop(s.[rafthttp.snapshotReceives, go!"running"] ↦ (null : Loc) ∨
    ∃ (m : Loc) (M : GMap Loc Unit), ⌜m ≠ null⌝ ∗ s.[rafthttp.snapshotReceives, go!"running"] ↦□ m ∗ m ↦$ M ∗
      □ ∀ rc : Loc, ⌜(M !! rc).isSome⌝ -∗ ∃ w : GoInterface,
        rc.[_root_.Perennial.net.http.ResponseController, go!"rw"] ↦□ w ∗ http.readDeadlineOk w)

/-- What the tracker's mutex guards. While not stopped: the wait group's `Add` right, and the shares not lent, which
with what the receives give back make up `Sh q0`. -/
def recvLockP (s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) : IProp GF :=
  iprop(∃ st : Bool, s.[rafthttp.snapshotReceives, go!"stopped"] ↦ st ∗ recvRunning s ∗
    ghostVar γf (1 : Qp).half st ∗
    (if st then iprop(True) else iprop(∃ (n : Nat) (q : Qp) (P : IProp GF),
      recvAdder γv (s.[rafthttp.snapshotReceives, go!"wg"]) n P ∗ Sh q ∗ (P -∗ Sh q -∗ |NC={⊤}=> Sh q0))))

/-- **What the receives share, `Sh`, splits in halves and joins again** (persistent); the join may take a step, as the
snapshot directory's shares do, each naming the directory by itself. -/
def recvShareLaw (Sh : Qp → IProp GF) : IProp GF :=
  iprop(□ (∀ q : Qp, Sh q -∗ Sh q.half ∗ Sh q.half) ∗ □ (∀ q : Qp, Sh q.half -∗ Sh q.half -∗ |NC={⊤}=> Sh q))

instance recvShareLaw_persistent (Sh : Qp → IProp GF) : Persistent (recvShareLaw Sh) := by
  unfold recvShareLaw; infer_instance

/-- **The tracker of the snapshot receives** at `s` (persistent; see the file header). -/
def snapRecvOk (s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) : IProp GF :=
  iprop((∃ γm, sync.isMutex γm (s.[rafthttp.snapshotReceives, go!"mu"]) (recvLockP s γv γf Sh q0)) ∗
    recvShareLaw Sh)

instance snapRecvOk_persistent (s : Loc) (γv γf : GName) (Sh : Qp → IProp GF) (q0 : Qp) :
    Persistent (snapRecvOk s γv γf Sh q0) := by
  unfold snapRecvOk; infer_instance

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- **The tickets**: the authority (for `snapRecvOk_init`) and all of them. -/
theorem recvTicks_alloc :
    ⊢ |==> ∃ γv : GName, ownTokAuth (GF := GF) γv recvTicks ∗ ownToks γv recvTicks := by
  imod ownTokAuth_alloc (GF := GF) with ⟨%γv, Ha⟩
  imod ownTokAuth_add recvTicks γv 0 $$ Ha with ⟨Ha, Ht⟩
  imodintro
  iexists γv
  rw [Nat.zero_add]
  iframe

/-- **The tracker, from a zero `snapshotReceives`** and all of what it shares out. -/
theorem snapRecvOk_init (s : Loc) (γv : GName) (Sh : Qp → IProp GF) (q0 : Qp) :
    ⊢ s ↦ (zero_val rafthttp.snapshotReceives) -∗ ownTokAuth γv recvTicks -∗
      recvShareLaw Sh -∗ Sh q0 ={⊤}=∗
      ∃ γf : GName, snapRecvOk s γv γf Sh q0 ∗ recvStop γf := by
  iintro Hs Hall #Hsp Hsh
  iStructNamed Hs
  imod sync.init_WaitGroup (recvWgN.@"wg") _ $$ wg with ⟨%γwg, #His, Hctr, Hwait⟩
  imod ownApropAuth_alloc (GF := GF) with ⟨%γap, Hap⟩
  imod ownTokAuth_alloc (GF := GF) with ⟨%γnd, Hnd⟩
  icases (join.ownTokAuth_halves γnd 0).1 $$ Hnd with ⟨Hnd1, Hnd2⟩
  imod ownToks_0 (GF := GF) γnd with Hnd0
  imod ownToks_0 (GF := GF) γv with Hv0
  ihave Hfrag := ownApropFrag_0 (GF := GF) γap
  imod ownTokAuth_alloc (GF := GF) with ⟨%γdep, Hdep⟩
  imod inv_alloc (recvWgN.@"inv") ⊤ (recvJoinInv (GF := GF) ⟨γwg, γap, γnd, γdep⟩ γv)
    $$ [Hctr Hnd1 Hnd0 Hfrag Hdep Hall Hv0] with #Hinv
  · inext
    unfold recvJoinInv
    iexists W32 0, 0, 0, 0, iprop(True)
    iframe
    isplitr
    · itrivial
    ipureintro; decide
  imod ghostVar_alloc false with ⟨%γf, Hf⟩
  icases (ghostVar_split_half γf 1 _).1 $$ Hf with ⟨Hf1, Hf2⟩
  imod sync.init_Mutex (recvLockP s γv γf Sh q0) ⊤ _ $$ mu [stopped running Hf1 Hwait Hap Hnd2 Hsh]
    with ⟨%γm, #Hmu⟩
  · inext
    iunfold recvLockP
    iexists false
    iframe stopped Hf1
    isplitl [running]
    · iunfold recvRunning; ileft; iexact running
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists 0, q0, iprop(True)
    iframe Hsh
    isplitl
    · unfold recvAdder
      iexists ⟨γwg, γap, γnd, γdep⟩, iprop(True)
      iframe Hwait Hap Hnd2
      isplitr
      · iintro H; iexact H
      unfold isRecvJoin; iframe #
    iintro - H; iapply ncfupd_ret; iexact H
  imodintro
  iexists γf
  iunfold recvStop
  iframe Hf2
  iunfold snapRecvOk
  iframe Hsp
  iexists γm; iexact Hmu

set_option maxHeartbeats 400000 in
/-- `Add(1)` of a receive with its ticket: a `Done` right for it. -/
theorem recvJoin.wp_Add
    (P' : IProp GF) (γv : GName) (wg : Loc) (n : Nat)
    (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ recvAdder γv wg n P ∗ recvTick γv }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); recvAdder γv wg (n + 1) iprop(P ∗ P') ∗ recvDone γv wg P' }} := by
  wp_start_folded as ⟨Had, Htok⟩
  unfold recvAdder
  icases Had with ⟨%γ, %P0, Hwait, Hap, Hadded, Himp, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isRecvJoin at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv⟩
  wp_apply_core sync.WaitGroup.wp_Add wg (W64 1) γ.wgGn (recvWgN.@"wg") $$ [] [-]
  · iframe #
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iunfold recvJoinInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %j, %Pdone, Hwgo, >Hadded_inv, Hdone_toks, Hdone_ap,
    HPdone, >Hjt, >Hdep, >Hall, >%Hctr⟩
  iunfold recvTick at Htok
  icombine Hjt Htok as Hjt
  icombine Hall Hjt gives %Hlt
  have hT := recvTicks_lt
  iapply fupd_mask_intro (sync.wg_mask_ndot_ne recvWgN "wg" "inv" (by decide))
  iintro Hmask
  inext
  icombine Hadded Hadded_inv gives %Hc
  obtain ⟨-, Heq⟩ := Hc
  subst Heq
  obtain ⟨Hc0, Hc1, Hc2⟩ := Hctr
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have h2 : W32 (sint.Z (W64 1)) = W32 1 := by decide
  have hz : sint.Z (ctr + W32 1) = sint.Z ctr + 1 := by word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hwait
  iintro Hwait Hwgo
  imod Hmask with -
  imod ownApropAuth_add P' γ.apGn P0 n $$ Hap with ⟨Hap, Hdone_ap'⟩
  ihave Hadded := (join.ownTokAuth_halves γ.ndGn n).2 $$ [Hadded Hadded_inv]
  · iframe
  imod ownTokAuth_S γ.ndGn _ $$ Hadded with ⟨Hadded, Hnd_tok⟩
  icases (join.ownTokAuth_halves γ.ndGn _).1 $$ Hadded with ⟨Hadded, Hadded_inv⟩
  imod ownTokAuth_S γ.depGn j $$ Hdep with ⟨Hdep, Hdep_tok⟩
  imod Hclose $$ [Hwgo Hadded_inv Hdone_toks Hdone_ap HPdone Hjt Hdep Hall] with -
  · inext
    unfold recvJoinInv
    iexists ctr + W32 (sint.Z (W64 1)), n + 1, done, j + 1, Pdone
    iframe
    ipureintro
    rw [h2, hz]
    refine ⟨by omega, by push_cast; omega, by push_cast; omega⟩
  imodintro
  iapply HΦ
  isplitl [Hwait Hap Hadded Himp]
  · iexists γ, iprop(P0 ∗ P')
    iframe Hwait Hap Hadded Hj
    iintro ⟨H1, H2⟩
    iframe H2
    iapply Himp $$ H1
  unfold recvDone
  iexists γ
  iframe Hdone_ap' Hnd_tok Hdep_tok Hj

set_option maxHeartbeats 400000 in
/-- `Done()` of a receive: `P` passed to the `Wait`, its ticket back. -/
theorem recvJoin.wp_Done
    (γv : GName) (wg : Loc) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ recvDone γv wg P ∗ P }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); recvTick γv }} := by
  wp_start_folded as ⟨Hd, HP⟩
  unfold recvDone
  icases Hd with ⟨%γ, Hap, Hnd_tok, Hdep_tok, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isRecvJoin at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv⟩
  wp_apply_core sync.WaitGroup.wp_Done wg γ.wgGn (recvWgN.@"wg") $$ [] [-]
  · iframe #
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  iapply fupd_mask_intro (sync.wg_mask_ndot_ne recvWgN "wg" "inv" (by decide))
  iintro Hmask
  inext
  iunfold recvJoinInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %j, %Pdone, Hwgo, Hadded_inv, Hdone_toks, Hdone_ap,
    HPdone, Hjt, Hdep, Hall, %Hctr⟩
  icombine Hdep Hdep_tok gives %Hj1
  icombine Hnd_tok Hdone_toks as Hdone_toks
  icombine Hadded_inv Hdone_toks gives %Hle
  icombine Hap Hdone_ap as Hdone_ap
  obtain ⟨Hc0, Hc1, Hc2⟩ := Hctr
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  ihave Hjt : ownToks γv (1 + j') $$ [Hjt]
  · rw [Nat.add_comm 1 j']; iexact Hjt
  icases ownToks_add_1 j' 1 γv $$ Hjt with ⟨Htok, Hjt⟩
  have hz : sint.Z (ctr - W32 1) = sint.Z ctr - 1 := by word
  iexists ctr
  iframe Hwgo
  isplitr
  · ipureintro; constructor <;> word
  iintro Hwgo
  imod Hmask with -
  imod ownTokAuth_delete_S γ.depGn j' $$ Hdep Hdep_tok with Hdep
  imod Hclose $$ [Hwgo Hadded_inv Hdone_toks Hdone_ap HP HPdone Hjt Hdep Hall] with -
  · inext
    unfold recvJoinInv
    iexists ctr - W32 1, added, 1 + done, j', iprop(P ∗ Pdone)
    iframe Hwgo Hadded_inv Hdone_ap Hjt Hdep Hall
    rw [Nat.add_comm 1 done]
    iframe Hdone_toks
    isplitl [HP HPdone]
    · iframe
    ipureintro
    rw [hz]
    refine ⟨by omega, by push_cast; omega, by push_cast; omega⟩
  imodintro
  iapply HΦ
  iunfold recvTick
  iexact Htok

set_option maxHeartbeats 400000 in
/-- `Wait()`: what every `Done` since the last `Wait` passed. -/
theorem recvJoin.wp_Wait
    (γv : GName) (wg : Loc) (n : Nat) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ recvAdder γv wg n P }}
      (App (Val (wg @!! go.GoType.PointerType WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); ▷ P ∗ recvAdder γv wg 0 iprop(True) }} := by
  wp_start_folded as Ha
  iapply wp_fupd
  unfold recvAdder
  icases Ha with ⟨%γ, %P0, Hwait, Hap, Hadded, Himp, #Hj⟩
  ihave #Hj2 := Hj
  iunfold isRecvJoin at Hj2
  icases Hj2 with ⟨#Hwg, #Hinv⟩
  iapply fupd_wp
  imod fupd_mask_subseteq (E1 := ⊤) (E2 := ↑(recvWgN.@"wg")) (fun _ _ => CoPset.mem_full) with Hmask
  imod sync.alloc_wait_token wg γ.wgGn (recvWgN.@"wg") 0 (by decide) $$ Hwg Hwait with ⟨Hwaiter, Htok⟩
  imod Hmask with -
  imodintro
  wp_apply_core sync.WaitGroup.wp_Wait wg γ.wgGn (recvWgN.@"wg") $$ [Htok] [-]
  · iframe #; iframe
  imod inv_acc (E := ⊤ \ ↑(recvWgN.@"wg")) (sync.wg_mask_ndot_ne recvWgN "inv" "wg" (by decide)) $$ Hinv
    with ⟨Hi, Hclose⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold recvJoinInv at Hi
  icases Hi with ⟨%ctr, %added, %done, %j, %Pdone, Hwgo, Hadded_inv, Hdone_toks, Hdone_ap,
    HPdone, Hjt, Hdep, Hall, %Hctr⟩
  iexists ctr
  iframe Hwgo
  iintro %Hctr_zero Hwgo
  have hctr : ctr = W32 0 := by
    apply BitVec.eq_of_toInt_eq; simpa [sint.Z] using Hctr_zero
  subst hctr
  obtain ⟨-, Hc1, Hc2⟩ := Hctr
  have hdone : added = done := by simp only [show sint.Z (W32 0) = 0 from rfl] at Hc1; omega
  have hj : j = 0 := by omega
  subst hdone hj
  icombine Hadded Hadded_inv gives %Hc
  obtain ⟨-, Heq⟩ := Hc
  rw [← Heq]
  icombine Hdone_ap Hap gives #HPeq
  imod ownApropAuth_reset γ.apGn P0 Pdone _ $$ Hap Hdone_ap with Hap
  ihave Hadded := (join.ownTokAuth_halves γ.ndGn _).2 $$ [Hadded Hadded_inv]
  · iframe
  imod ownTokAuth_sub _ γ.ndGn _ $$ Hadded Hdone_toks with Hadded
  rw [Nat.sub_self]
  icases (join.ownTokAuth_halves γ.ndGn 0).1 $$ Hadded with ⟨Hadded, Hadded_inv⟩
  imod Hmask with -
  ihave Hfrag := ownApropFrag_0 (GF := GF) γ.apGn
  imod ownToks_0 (GF := GF) γ.ndGn with Hdone_toks
  imod Hclose $$ [Hwgo Hadded_inv Hdone_toks Hfrag Hjt Hdep Hall] with -
  · inext
    unfold recvJoinInv
    iexists W32 0, 0, 0, 0, iprop(True)
    iframe
    isplitr
    · itrivial
    ipureintro
    exact ⟨by decide, by decide, by simp⟩
  imodintro
  iintro Hwt
  imod fupd_mask_subseteq (E1 := ⊤) (E2 := ↑(recvWgN.@"wg")) (fun _ _ => CoPset.mem_full) with Hmask
  imod sync.dealloc_wait_token wg γ.wgGn (recvWgN.@"wg") (0 + 1) (by decide) $$ Hwg Hwaiter Hwt with H
  imod Hmask with -
  imodintro
  iapply HΦ
  isplitl [HPdone Himp]
  · icases HPeq with ⟨HPa, HPb⟩
    ihave H : (▷ P0 : IProp GF) $$ [HPdone]
    · iapply HPa
      inext
      iexact HPdone
    inext
    iapply Himp $$ H
  iexists γ, iprop(True)
  rw [show (0 : Int) + 1 - 1 = 0 from rfl]
  iframe
  isplitr
  · iintro _; itrivial
  iexact Hj

end proof

end EtcdGrove
end Perennial
