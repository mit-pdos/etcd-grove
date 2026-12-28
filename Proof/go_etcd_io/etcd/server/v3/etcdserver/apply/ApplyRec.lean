/-
`apply.Apply` at the uber-applier's recorded-state triple: `Apply.spec` (parametric in the
`UberApplier`'s `Apply` contract) instantiated with `uberApplier.Apply.spec`, through `applierFor`.
Lean-first (no Rocq counterpart). Step 6 of the auth-mode merge (2026-10-30;
`notes/decisions.md`, "Step 6: one `apply.Apply.spec`").
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.Apply
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Apply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The backend's tokens and the critical section's contract, at whichever backend the tie
names** (strict M1, 2026-11-06): for a backend `B` of the tie, a write-back and a reader token of
`B` (`bkWT`, `bkRT`) and, with `v3`, the hook's run at `B`'s batch lock (`hookRun (E.Pk B) E.f`)
and the caller's update; the tie given back. What `specRec`'s caller adds to the applier state
for `uberApplier.Apply`'s `kvOwnPre` (the server: at its tie's backend `d`). (d6 round (B) B1, 2026-12-08) The
caller's update is the KV writer's close of `csContractK Ch c rq log` (`kvOwnPre`'s contract). -/
def apply.bkToks (v3 : Bool) (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) (cl : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := apply.noRd) : IProp GF :=
  iprop(∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ apply.bkWT B ∗ apply.bkRT B ∗
    (match apply.cmpLoanRev v3 Ch rq with
     | some rev => iprop(Pre -∗ apply.cmpCS true E (E.Pk B) Pre Q Post (BLf B) rev)
     | none => if v3 then iprop(mvcc.api.hookRun (E.Pk B) E.f Pre Q (BLf B) ∗
       -- (2026-12-14, #84 7703922381) at `LeasePrimary`, the lease-primary write's close (`apply.lpCl`)
       (if apply.dispatchKind rq = .leasePrimary then apply.lpCl (E.Pk B) Q Post B E.γck cl else
       (Q -∗ ∃ x : Ch.X, Ch.I x ∗ (((Ch.I x ∗ ⌜apply.closeOk c rq log E.lg T X log⌝) ∨ ∃ pend, Ch.O pend x ∗
         ⌜apply.closeOk c rq log E.lg T X (mvcc.commitLog log pend)⌝)
         ={⊤}=∗ E.Pk B ∗ Post))))
     else iprop(True)))

/-- I-L. (D67 lead 24) **`bkToks` at the installed writer's cluster save**: for a backend `B` of the tie, its tokens
and, with `v3`, the hook's run and the writer's one close (`restWrCl`, `writerCluster_pre`'s output as is). -/
def apply.bkToksC (v3 : Bool) (E : AEnv GF) (rq : IRRModel) (rs : apply.RestM) (Pre Q Post : IProp GF)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := apply.noRd) : IProp GF :=
  iprop(∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ apply.bkWT B ∗ apply.bkRT B ∗
    (if v3 then iprop(mvcc.api.hookRun (E.Pk B) E.f Pre Q (BLf B) ∗ apply.restWrCl E rq rs Q Post B)
     else iprop(True)))

/-- I-L. (D67 lead 24) The write's tokens: the installed writer's (`cc`) or the ordinary `bkToks`. -/
def apply.bkToksO (cc v3 : Bool) (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain) (rq : IRRModel)
    (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (rs : apply.RestM) (Pre Q Post : IProp GF) (cl : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := apply.noRd) : IProp GF :=
  if cc then apply.bkToksC v3 E rq rs Pre Q Post BLf else apply.bkToks v3 E Ch c rq log T X Pre Q Post cl BLf

/-- **The applier's contract, with what an entry does to the KV** (`Apply.spec` at the
uber-applier's recorded-state triple, `uberApplier.Apply.spec`, through `applierFor`; until step 6
of the auth-mode merge, 2026-10-30, this was `Apply.spec` itself). `apply.Apply(lg, e, ua, w, v3)`
decodes the entry `e`'s request `rq` (the premise: its data decode, `irrDecode`), computes its id
(`irrId rq = some id`: an id, or a header's) and, if it must (a waiter, `w.IsRegistered(id)`, with
the reader's resource `RD` of the wait, `waitOk`, given back; or
side effects, `noSideEffect`); an outcome waived for want of a waiter (`ApplyOut.waived`: not
applied, or a transaction's ranges not run) comes with what `IsRegistered`'s `false` told the
caller about the id (`G ot id`: to one that knew the id registered, that the registration is
gone; the request path's unit 4d), applies it through the `UberApplier` `ua` (`applierFor ua E Ch`).
* **The server's protocol** (as before unit 2): for `v3` (`ApplyBoth`) the entry's writes to the
  backend happen in **one** critical section of the batch lock of the tie's backend `B`
  (`LockInsideApply` ... `Unlock`), or not at all: in the first case the applier takes the lock
  (`E.Pk B`), runs the hook (`hookRun (E.Pk B) E.f Pre Q`, from the caller), writes (the caller's
  update `Q ={⊤}=∗ E.Pk B ∗ Post`) and unlocks; in the second it writes nothing, and the caller keeps
  `Pre`. Without `v3` (`ApplyV2storeOnly`) it writes nothing to the backend. The result is `nil` or
  has a readable `Err` (`resultErrOk`), the id is `rq`'s.
* **The KV** (unit 2): the apply thread's applier state `applyKV E Ch ua x` goes to `x'` by
  `applyStep rq v3 x x' out`, the result `applyResultIs`. (Strict M1, 2026-11-06: the backend's
  tokens at the tie's backend, `bkToks`, in place of mvcc's `storeWT`; the reader token given back,
  `bkRTOf E`; the floor `kvLogLb E.γs F` in place of mvcc's `idxCert`; the thread's token taken and
  given back.) The caller certifies the logs the request may commit (`certPreV`). The applier
  state holds the apply thread's compaction resources at `x.crev` (`cmpOwn`), which `applyStep`
  moves. The rest state's premise `restReqOk`, `dispatch`'s. (Lease timing S5 stage B, ledger 2026-12-07) The apply
thread's claim half and the lease-primary resource, `uberApplier.Apply.spec`'s; (S5c, ledger 2026-12-10 pg19) its claim
evidence (`lpEv`). (#90 pg54/pg59) The record's TTL at the dispatched outcome (`grantTTLMt`, `uberApplier.Apply.spec`'s),
for `srvRestAt`'s `leaseTTLsMt`. -/
abbrev apply.Apply.specRec : Prop :=
  ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 cc : Bool) (E : AEnv GF) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (T U : List w64) (cl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.applierFor ua E Ch ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.bkToksO cc v3 E Ch x.chain rq x.log T (fun _ => True) rs Pre Q Post cl apply.bkRd ∗ Pre ∗
      apply.applyKV E Ch ua x ∗ apply.certPreV v3 E x.chain rq x.log ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq ∧ (v3 = true → apply.cmpAdmit x.log rq) ∧ apply.dispatchModeOk E.authMode cl rq v3 ∧
        apply.restReqOk v3 rq rs ∧ apply.restAlarmOk rq v3 rs⌝ ∗
      ⌜(E.lg = true → v3 = true → apply.winTgt E.win rq x.log T) ∧ (E.lg = false → E.win = none)⌝ ∗
      □ (⌜v3 = true⌝ → apply.cmpPermRq E rq) ∗ □ (⌜v3 = true⌝ → apply.grantPermRq E rq) ∗
      apply.ltHalf E T ∗ apply.everOwn E U ∗ □ (⌜v3 = true⌝ → apply.grantFresh E rq U) ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗
      srvApi.kvLogLb E.γs F ∗ E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ ⌜apply.ccOk cc v3 E rq⌝ ∗
      E.RO rs ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3 }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ RD ∗ E.FS ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV E Ch ua x' ∗
        apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out (apply.grantIdsA rq v3 out T)) ∗
        apply.everOwn E (apply.grantIdsA rq v3 out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq v3 o t⌝ ∗ E.RO (apply.revokeRestA T rq v3 out
          (apply.grantRestA t rq v3 out (apply.restOut rq v3 out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq v3 T out⌝ ∗ apply.grantResA E rq out ar ∗
        apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧
          (∀ o sk, out = .dispatched o sk → apply.chainAfterAt rq v3 rs x.chain x'.chain) ∧
          apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- (D67 step (B)) **Without `v3` the tokens lend no read**: `bkToks false` at any read family is at any other. -/
theorem apply.bkToks_false {BLf BLf' : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (Ch : apply.KChan GF)
    (c : apply.Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) :
    apply.bkToks false E Ch c rq log T X Pre Q Post cl BLf ⊢ apply.bkToks false E Ch c rq log T X Pre Q Post cl BLf' := by
  unfold apply.bkToks; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

/-- **The applier state with the tie's backend's tokens is `uberApplier.Apply`'s** (`kvOwnPre`). -/
theorem apply.kvOwnPre_of_toks {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain) (rq : IRRModel)
    (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    apply.kvOwn E log ∗ apply.bkToks v3 E Ch c rq log T X Pre Q Post cl BLf ∗ Pre ⊢
      apply.kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf := by
  iintro ⟨Hk, Ht, HPre⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iunfold apply.kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
  iunfold apply.bkToks at Ht
  ihave ⟨Htie, Hwt, Hrt, Hc⟩ := Ht $$ %B Htie
  iunfold apply.kvOwnPre
  iframe Hw Hll Hrd
  iexists B
  iframe Hmb Htk Hhk Htie Hwt Hrt
  cases he : apply.cmpLoanRev v3 Ch rq with
  | some rev =>
    isimp only [he] at Hc
    simp only [he]
    iapply Hc $$ HPre
  | none =>
    isimp only [he] at Hc
    simp only [he]
    cases v3
    · simp only [apply.cPreKL, apply.cPreK, Bool.false_eq_true, false_and, ↓reduceIte]
      iexact HPre
    · by_cases hk : apply.dispatchKind rq = .leasePrimary
      · simp only [apply.cPreKL, hk, and_self, ↓reduceIte, apply.cPreLP] at *
        iframe HPre Hc
      · simp only [apply.cPreKL, hk, and_false, ↓reduceIte, apply.cPreK, apply.csContractK] at *
        iframe HPre Hc

/-- I-L. (D67 lead 24) `kvOwnPre_of_toks` at either write. -/
theorem apply.kvOwnPreO_of_toks {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (cc v3 : Bool) (E : AEnv GF)
    (Ch : apply.KChan GF) (c : apply.Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) {X : Outcome → Prop}
    (rs : apply.RestM) (Pre Q Post : IProp GF) :
    apply.kvOwn E log ∗ apply.bkToksO cc v3 E Ch c rq log T X rs Pre Q Post cl BLf ∗ Pre ⊢
      apply.kvOwnPreO cc v3 E Ch c rq log T X rs Pre Q Post cl BLf := by
  cases cc
  · simp only [apply.bkToksO, apply.kvOwnPreO, Bool.false_eq_true, ↓reduceIte]
    exact apply.kvOwnPre_of_toks v3 E Ch c rq log T Pre Q Post
  simp only [apply.bkToksO, apply.kvOwnPreO, ↓reduceIte]
  iintro ⟨Hk, Ht, HPre⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iunfold apply.kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
  iunfold apply.bkToksC at Ht
  ihave ⟨Htie, Hwt, Hrt, Hc⟩ := Ht $$ %B Htie
  iunfold apply.kvOwnPreC
  iframe Hw Hll Hrd
  iexists B
  iframe Hmb Htk Hhk Htie Hwt Hrt
  cases v3
  · simp only [apply.cPreC, Bool.false_eq_true, ↓reduceIte]
    iexact HPre
  · simp only [apply.cPreC, ↓reduceIte]
    iframe HPre Hc

omit package_sem in
open Iris.ProofMode in
/-- A persistent premise gives its `v3`-guarded form (R2d'a A3, DRAFT: `Apply.specRec`'s,
`uberApplier.Apply.spec`'s and `dispatch.spec`'s premises read only by `dispatch`'s `v3` cases). -/
theorem apply.v3Gate (b : Bool) (X : IProp GF) [Persistent X] : X ⊢ □ (⌜b = true⌝ → X) := by
  iintro #H
  imodintro
  iintro _
  iexact H

/-- **`Apply.specRec` from `Apply.spec`**: the method contract is `uberApplier.Apply.spec` at
`applierFor`'s pointer, its pre the applier state and the write's resources, its post
`uberApplier.Apply.spec`'s. -/
theorem apply.Apply.spec_rec (hA : apply.Apply.spec (GF := GF) (hG := hG))
    (hUA : apply.uberApplier.Apply.spec (GF := GF) (hG := hG)) :
    apply.Apply.specRec (GF := GF) (hG := hG) := by
  intro lg e m ua w v3 cc E Ch Pre Q Post x rq id RD K G ot F rs T U cl
  wp_start_folded as ⟨#Hfor, #Hwok, HRD, HK, #Hlg, #He, Htoks, HPre, Hkv, #Hcp, %Hprem, %Hwin, #Hcpr,
    #Hgp, HLt, HEv, #HGf, Hrv, Htt, #HF, HFS, HSp, %Hcc, HRO, Hcl, Hlr, Hlw, Hle, Hge⟩
  obtain ⟨Hdec, Hid, Hrq, Hdk, Hca, Hmd, Hrr⟩ := Hprem
  ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  iunfold apply.applierFor at Hfor
  icases Hfor with ⟨%p, %opts, %Hua, #Hu⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p', %Hua', Hown, Hkv, Hco⟩
  subst Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua'
  subst this
  ihave Hkp := apply.kvOwnPreO_of_toks cc v3 E Ch x.chain rq x.log T rs Pre Q Post $$ [Hkv Htoks HPre]
  · iframe Hkv Htoks HPre
  wp_apply (hA lg e m (interface.mkOk (go.GoType.PointerType uberApplier.ty) #p) w v3 rq id RD K G ot
      iprop(apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPreO cc v3 E Ch x.chain rq x.log T (fun _ => True) rs Pre Q Post cl apply.bkRd ∗ apply.applyTok E ∗ E.FS ∗
        (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗ apply.cmpOwn E x.crev Ch.loan ∗
        apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.revokeOwn E rq ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗
        apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3)
      (fun sk ar => iprop(apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
        apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
        apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out (apply.grantIdsA rq v3 out T)) ∗
        apply.everOwn E (apply.grantIdsA rq v3 out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq v3 o t⌝ ∗ E.RO (apply.revokeRestA T rq v3 out
          (apply.grantRestA t rq v3 out (apply.restOut rq v3 out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq v3 T out⌝ ∗ apply.cmpOwn E x'.crev Ch.loan ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o sk) ∧
          (∀ o sk', out = .dispatched o sk' → apply.chainAfterAt rq v3 rs x.chain x'.chain) ∧
          apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.resTrace ar ∗ apply.grantResA E rq out ar ∗ apply.opAnsRA E rq T rs out ar ∗
        apply.applyResultIs rq v3 x.log ar out ∗
        apply.applyAuthRes E.authMode x.chain rq v3 out)))
      $$ [HRD HK Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge] as %ar %id' ⟨HRD, %Hid', Hout⟩
  · iframe # HRD HK Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge
    isplitr
    · ipureintro; exact ⟨Hdec, Hid⟩
    iexists ⟨go.GoType.PointerType uberApplier.ty, #p⟩
    isplitr
    · ipureintro; rfl
    iintro !> %r %sk
    wp_start_folded as ⟨#Hwr, %Hskt, Hown, Hkp, Htt, HFS, HSp, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, Hlw, Hle, Hge⟩
    wp_apply (hUA E Ch p opts x r rq sk v3 cc F Pre Q Post rs T U cl)
        $$ [Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge] as %ar HQ
    · iframe # Hown Hkp Htt HFS HSp HRO Hco HLt HEv Hrv Hcl Hlr Hlw Hle Hge
      isplitr
      · ipureintro; exact ⟨Hrq, Hdk, Hca, Hmd⟩
      isplitr
      · ipureintro; exact Hwin
      isplitr
      · ipureintro; exact Hskt
      ipureintro; exact ⟨Hrr, Hcc⟩
    iapply HΦ; iexact HQ
  subst Hid'
  icases Hout with (⟨%sk, ⟨Hcl, Hlr, Htt, Hrt, HFS, %x', %out, Hown, Hkv, HPP, HLt, HEv, Hrv, HRO, %Hgo, Hco, %Hst, Htr, Hgr, Hvr, Hres, #Hauth⟩, Hwv⟩ |
    ⟨%Hnil, HG, Hown, Hkp, Htt, HFS, HSp, HRO, Hco, HLt, HEv, Hrv, Hcl, Hlr, -⟩)
  · ihave ⟨#Hok, Hres⟩ := apply.applyResultIs_resultErrOk rq v3 x.log ar out $$ Hres
    iapply HΦ
    iframe Hcl Hlr HRD HFS Htt Hrt
    iframe Hok Htr
    isplitr
    · ipureintro; rfl
    iexists x', out
    iframe Hres HRO Hauth HLt HEv Hrv Hgr Hvr %Hgo HPP
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p; iframe Hown Hkv Hco; ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨Hst.1, Hst.2.2.1, Hst.2.2.2⟩
    icases Hwv with (%Hsk | HG)
    · ileft; ipureintro
      rcases Hst.2.1 with h | ⟨o, h⟩ <;> subst h <;> simp [apply.ApplyOut.waived, Hsk]
    · iright; iexact HG
  · obtain ⟨Har, hns⟩ := Hnil
    subst Har
    icases apply.kvOwnPreO_kvOwn cc v3 E _ _ _ x.log _ rs Pre Q Post $$ Hkp with ⟨Hkv, Hrt, HPre⟩
    iapply HΦ
    rw [apply.claimNext_other (apply.not_leasePrimary_noSide Hrq hns)]
    iframe Hcl Hlr HRD HFS Htt Hrt
    isplitr
    · iunfold apply.resultErrOk; ileft; ipureintro; rfl
    isplitr
    · iapply apply.resTrace_null
    isplitr
    · ipureintro; rfl
    iexists x, .skipped
    simp only [apply.applyResultIs, apply.restOut, apply.grantIdsA, apply.grantRestA,
      apply.grantOutOkA, apply.grantResA, apply.revokeIdsA, apply.revokeRestA, apply.opAnsRA]
    iframe HLt HEv Hrv
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p; iframe Hown Hkv Hco; ipureintro; rfl
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ _
        (And.intro (apply.not_leasePrimary_noSide Hrq hns)
          (apply.applyNoEff_skipped (T := T) (rs := rs) (by simp [apply.applyStep, hns]))))
      iexact HPre
    isplitl [HRO]
    · iexists (apply.grantTTLW rq)
      isplitr
      · ipureintro; exact ⟨apply.grantTTLOk_w rq, fun _ _ h => by cases h⟩
      iexact HRO
    isplitr
    · ipureintro; trivial
    isplitr
    · itrivial
    isplitr
    · itrivial
    isplitr
    · ipureintro
      refine ⟨apply.applyStepCl_of (apply.not_claimSkips_noSide Hrq hns) ?_, ⟨fun _ _ h => by simp at h, ?_⟩⟩ <;>
        simp [apply.applyStep, apply.applyFloorOk, hns]
    isplitr
    · itrivial
    isplitr
    · simp only [apply.applyAuthRes]; itrivial
    iright; iexact HG

end proof

end EtcdGrove
end Perennial
