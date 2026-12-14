/-
**`apply.Apply(lg, e, uberApply, w, shouldApplyV3)` on an admitted admin request in the mode
`on`** (the auth plan's E2o, 2026-10-26; `notes/decisions.md`, "E2o of the auth plan"). Lean-first
(no Rocq counterpart).

A second triple of `apply.Apply` (`apply.go`), beside its spec (`Spec/.../apply/Apply.lean`), for
the entries whose request the mode `on` admits by its shape (`adminKindOk`): the same code as
`Apply.wp_proof`'s (decode the entry, its ID, the waiter check, the wrapper), with the call to the
uber-applier through its admin triple (`uberApplier.Apply.adminSpec`, `ApplyAdmin.lean`). Without
a waiter and without side effects the request is skipped and nothing is spent (`adminOut`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyAdmin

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

/-- **The `UberApplier` `ua` with its base applier's admin triples** (the auth plan's E2o;
persistent; E2v: the triples themselves, for the authority family `Own`, rather than the store's
`isAuthStepsX` they come from, `uberAuthSteps_of_stepsX`): `uberIs` and
the base applier's admin triples with the store's write resource `W`. -/
def apply.uberAuthSteps (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (G : Prop := True) : IProp GF :=
  iprop(∃ (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions),
    ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗ apply.uberIs E Ch p opts ∗
    ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
      apply.applierAdmin E (apply.baseChain E.authOn) base W Own G)

instance apply.uberAuthSteps_persistent (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (G : Prop) : Persistent (apply.uberAuthSteps ua E Ch W Own G) := by
  unfold apply.uberAuthSteps; infer_instance

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`apply.Apply(lg, e, ua, w, shouldApplyV3)` on an admitted admin request in the mode
`on γa`** (see the file header): `Apply.spec`'s precondition but for the KV floor, the store's
write token, the rest buckets and the certificates, with `adminKindOk rq` in place of `rqOk`, the
uber-applier's admin step facts, the authority with its fuel, a time receipt and `W`;
`Apply.spec`'s postcondition but for the rest buckets, with `W` back and the admin outcome.
(Strict M1, 2026-11-06: as `Apply.kvSpecL`, the apply thread's KV resources `kvOwnPre` with the
contract at `kvBk`'s backend in place of the hook's triple, `Pre` and `applyKV`; the thread's token
in and back with a reader token of the backend.) -/
abbrev apply.Apply.adminSpec : Prop :=
  ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (W : IProp GF)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (T : List w64) (cl : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberAuthSteps ua E Ch W Own AG ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      (∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
        apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPre v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl ∗ apply.cmpOwn E x.crev Ch.loan) ∗
      apply.applyTok E ∗
      ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id ∧ apply.adminKindOk rq ∧
        apply.dispatchOk E.authOn rq ∧ E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧
        (apply.needAdminPermission rq = true → AG)⌝ ∗
      Own γa hs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ W ∗ (if v3 then apply.adminExtra E γa rq hs Pre else iprop(True)) }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.applyTok E ∗ apply.bkRTOf E ∗
      RD ∗ apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop), apply.applyKV E Ch ua x' ∗ apply.cPost v3 Pre Post k ∗
        ⌜apply.applyStep rq v3 x x' out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        (⌜out.waived = false⌝ ∨ G ot id) ∗ W ∗ apply.adminOut Own γa E.authMode hs rq v3 ar k out }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The uber-applier's admin triples carrying `X`** (the auth plan's E2v): from the store's
`isAuthStepsX` (of the real store with the tie, `isAuthStepsX_of_authInvT`) with the fuel triples
carrying `X`, for the authority with its fuel and `X`. -/
theorem apply.uberAuthSteps_of_stepsX
    (hUA : apply.applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG))
    (hRA : apply.applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG))
    (hUGR : apply.applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG))
    (hRGP : apply.applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG))
    (hAE : apply.applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG))
    (hAD : apply.applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG))
    (hUD : apply.applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG))
    (hUC : apply.applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG))
    (hURR : apply.applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG))
    (hRD : apply.applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG))
    (hRRP : apply.applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG))
    (hAu : apply.applierV3backend.Authenticate.specX (GF := GF) (hG := hG))
    (E : apply.AEnv GF) {Ch : apply.KChan GF} (X : List auth.AuthState → IProp GF) (W : IProp GF) (p : Loc)
    (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions) {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberIs E Ch p opts ∗
        (□ ∀ B : mvcc.KBReal, apply.isAuthStepsX opts.AuthStore' (E.Pk B) E.f E.authMode X W (apply.bkWTFor E) E.RD G) ⊢
      apply.uberAuthSteps (interface.mkOk (go.GoType.PointerType uberApplier.ty) #p) E Ch W
        (fun γa h => iprop(auth.authOwnFu γa h ∗ X h)) G := by
  iintro ⟨#Hpkg, #Hu, #Hst⟩
  iunfold apply.uberAuthSteps
  iexists p, opts
  iframe Hu
  isplitr
  · ipureintro; rfl
  iapply apply.applierAdmin_uberX hUA hRA hUGR hRGP hAE hAD hUD hUC hURR hRD hRRP hAu E X W p opts $$ [Hpkg Hu Hst]
  iframe #

set_option hygiene false in
/-- The call `uberApply.Apply(wrapper, v3)` through its admin triple and the postcondition. -/
local macro "call_tail_admin" : tactic => `(tactic| (
  wp_apply (hUA AG E Ch p opts x «$r0_ptr» rq sk v3 Pre Q Post W γa hs Own)
      $$ [Hown Hkv Htt Ho Hrc Hwb HW Hx] as %ar ⟨Htt, Hrt, %x', %out, %k, Hown, Hkv, HPP, %Hst, Htr, Hres, #Hauth, HW, Hdone⟩
  · iframe # Hown Hkv Htt Ho Hrc Hwb HW Hx
    isplitr
    · ipureintro; exact ⟨Hmode, Hadm, Hdk, Hrb, Hag⟩
    ipureintro
    intro h
    rw [← hsk] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    cases ht : rq.txn with
    | none => exact absurd (Hlt.2 ht) h.2
    | some _ => rfl
  ihave ⟨#Hok, Hres⟩ := apply.applyResultIs_resultErrOk rq v3 x.log ar out $$ Hres
  iapply HΦ
  iframe Htt Hrt HRD
  iframe Hok Htr
  isplitr
  · ipureintro; rfl
  iexists x', out, k
  iframe Hres Hauth HW Hdone HPP
  isplitl [Hown Hkv Hco]
  · iunfold apply.applyKV; iexists p
    rw [apply.applyStep_crev_nonCmp rq v3 x x' out (fun h => by simp [apply.adminKindOk, h] at Hadm) Hst.1]
    iframe Hown Hkv Hco; ipureintro; rfl
  isplitr
  · ipureintro; exact Hst.1
  icases Hwv with (%Hsk | HG)
  · ileft; ipureintro
    rcases Hst.2 with h | ⟨o, h⟩ <;> subst h <;> simp [apply.ApplyOut.waived, Hsk]
  · iright; iexact HG))

theorem apply.Apply.wp_admin
    (hMU : pbutil.MustUnmarshalMessage.specIRR (GF := GF) (hG := hG))
    (hZS : zap.Stringer.spec (GF := GF) (hG := hG))
    (hDbg : zap.Logger.Debug.spec (GF := GF) (hG := hG))
    (hNSE : apply.noSideEffect.spec (GF := GF) (hG := hG))
    (hUA : apply.uberApplier.Apply.adminSpec (GF := GF) (hG := hG)) :
    apply.Apply.adminSpec (GF := GF) (hG := hG) := by
  intro AG lg e m ua w v3 E Ch Pre Q Post x rq id RD K G ot W γa hs Own T cl
  wp_start as ⟨#Hfor, #Hwok, HRD, HK, #Hlg, #He, Hkv, Htt, %Hprem, Ho, Hrc, Hwb, HW, Hx⟩
  obtain ⟨Hdec, Hid, Hadm, Hdk, Hmode, Hrb, Hag⟩ := Hprem
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil $$ []
  · iPkgInit
  ihave ⟨%Hen, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
  wp_auto
  wp_apply (hMU raftReq_ptr _ d m.data DfracDiscarded rq) $$ [raftReq] as ⟨#HirrF, #Hufw, -⟩
  · iframe raftReq Hds
    ipureintro; exact Hdec
  ihave #Hirr := apply.internalRaftRequestFullIs_weak _ _ $$ HirrF
  wp_apply hZS as %f -
  wp_apply wp_slice_literal (l := [f])
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hDbg
  · iexact Hlg
  ihave #Hirr' := Hirr
  iunfold apply.internalRaftRequestIs at Hirr'
  icases Hirr' with ⟨%Hpn, #HID, ⟨%lh, #FH, #Hh⟩, -, -, -, ⟨%lt, #FT, #Ht⟩, -⟩
  ihave %Hlt := apply.optReqIs_txnW_null lt rq $$ Ht
  ihave %Hlh := apply.optReqIs_nil lh rq.header _ apply.headerIs_nn $$ Hh
  wp_auto
  wp_join iprop(id_ptr ↦ id) with [id] as id
  · -- `ID == 0`: the header's
    have Hid0 := Hid
    rw [apply.irrId_zero rq Hif] at Hid0
    wp_if_destruct
    · -- no header: `irrId rq = none`
      exfalso
      have hh : rq.header = none := Hlh.1 rfl
      simp [hh] at Hid0
    cases hhd : rq.header with
    | none => exact absurd (Hlh.2 hhd) Hif
    | some hm =>
      simp only [apply.optReqIs]
      iunfold apply.headerIs at Hh
      icases Hh with ⟨-, #HhID, -, -⟩
      wp_auto
      wp_join_done
      have : id = hm.id := by
        rw [hhd] at Hid0; exact (Option.some.inj Hid0).symm
      subst this
      iexact id
  · -- `ID != 0`: it
    have : id = rq.id := by
      rw [apply.irrId_nz rq Hif] at Hid; exact (Option.some.inj Hid).symm
    subst this
    iexact id
  iunfold waitOk at Hwok
  icases Hwok with ⟨%wi, %Hwi, #HIsReg⟩
  subst Hwi
  wp_apply HIsReg $$ [$HRD $HK] as %need ⟨HRD, Hneed⟩
  wp_join (Q := fun v => iprop(⌜v = #(!need && !decide (lt = null))⌝)) at (if: _ then _ else _)
  · cases need
    · wp_auto
      ipureintro; simp
    · wp_auto
      ipureintro; simp
  rename_i v
  iintro %Hv
  subst Hv
  wp_auto
  ihave ⟨Hw, %Hwn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  iStructNamed Hw
  ipersist InternalRaftRequest
  ipersist SkipRangeExecution
  ihave #Hwr : iprop(apply.irrWrapperFullIs «$r0_ptr» rq (!need && !decide (lt = null))) $$ []
  · iunfold apply.irrWrapperFullIs
    isplitr
    · ipureintro; exact Hwn
    iexists raftReq_ptr
    iframe #
    ipureintro; exact apply.irrDecode_utf8 _ rq Hdec
  -- the uber-applier
  iunfold apply.uberAuthSteps at Hfor
  icases Hfor with ⟨%p, %opts, %Hua, #Hu, #Hsteps⟩
  icases Hkv with ⟨%p', %Hua', Hown, Hkv, Hco⟩
  subst Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua'
  subst this
  generalize hsk : (!need && !decide (lt = null)) = sk
  cases need
  · -- no waiter: applied only with side effects
    icases Hneed with (%Hf | HG)
    · cases Hf
    wp_auto
    wp_apply (hNSE raftReq_ptr rq) $$ [] as %b %Hb
    · iframe #
    subst Hb
    cases hns : apply.noSideEffect rq
    · wp_auto
      ihave Hwv : iprop(⌜sk = false⌝ ∨ G ot id) $$ [HG]
      · iright; iexact HG
      call_tail_admin
    · wp_auto
      ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPre_kvOwn v3 E _ _ _ x.log _ Pre Q Post $$ Hkv
      iapply HΦ
      iframe Htt Hrt HRD
      isplitr
      · iunfold apply.resultErrOk; ileft; ipureintro; rfl
      isplitr
      · iapply apply.resTrace_null
      isplitr
      · ipureintro; rfl
      iexists x, .skipped, True
      simp only [apply.applyResultIs, apply.adminOut, apply.applyAuthRes]
      iframe HW Ho Hrc
      isplitl [Hown Hkv Hco]
      · iunfold apply.applyKV; iexists p; iframe Hown Hkv Hco; ipureintro; rfl
      isplitl [HPre]
      · iapply (apply.cPost_of_pre _ _ _ True trivial); iexact HPre
      isplitr
      · ipureintro; simp [apply.applyStep, hns]
      iright; iexact HG
  · -- a waiter: applied
    ihave Hwv : iprop(⌜sk = false⌝ ∨ G ot id) $$ []
    · ileft; ipureintro; rw [← hsk]; simp
    iclear Hneed
    wp_auto
    call_tail_admin


end proof

end EtcdGrove
end Perennial
