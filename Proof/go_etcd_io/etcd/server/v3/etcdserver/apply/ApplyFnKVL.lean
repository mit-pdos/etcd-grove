/-
**`apply.Apply(lg, e, uberApply, w, shouldApplyV3)` on a KV entry with the verdict at the latest
state** (the auth plan's E2y, 2026-10-26; `notes/decisions.md`, "E2y of the auth plan").
Lean-first (no Rocq counterpart).

A second triple of `apply.Apply` (`apply.go`), beside its spec (`Spec/.../apply/Apply.lean`) and
the admin one (`ApplyFnAdmin.lean`), for a KV entry (`isKVKind`) on the apply thread with no alarm
set or a `NOSPACE` one (`cap`, #89 piece E): the same code as `Apply.wp_proof`'s (decode the entry, its ID, the waiter check, the wrapper),
with the call to the uber-applier through its KV triple at the latest state
(`uberApplier.Apply.kvSpecL`, `ApplyKVL.lean`). A dispatched and applied request's outcome is
decided at the latest state for the request's principal (`kvOutL` at `principalOf rq`), the
hypothesis of E2t's `kv_applied_out_on` through `outcomeOn_of_kvOutL` (`KVOutcomeOn.lean`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.Apply
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier__Apply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Packaging
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyKVL

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

/-- A dispatched outcome's `skip` is the wrapper's. -/
theorem apply.dispatched_skip {out : apply.ApplyOut} {o : apply.Outcome} {b sk : Bool}
    (h : out = .rejected ∨ ∃ o', out = .dispatched o' sk) (hb : out = .dispatched o b) :
    out = .dispatched o sk := by
  rcases h with h | ⟨o', h⟩ <;> subst h <;> simp_all

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The `UberApplier` `ua` with its base applier's KV triples at the latest state** (the auth
plan's E2y; persistent): `applierFor`'s and the base applier's `applierKVL` for the resource
family `L` (of the auth applier, `applierKVL_auth`). -/
def apply.uberKVL (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) (tracked : Bool := false) : IProp GF :=
  iprop(∃ (p : Loc) (opts : go_etcd_io.etcd.server.v3.etcdserver.apply.ApplierOptions),
    ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗ apply.uberIs E Ch p opts ∗
    ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
      apply.applierKVL E Ch (apply.baseChain E.authOn) ci base L tracked)

instance apply.uberKVL_persistent (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) (tracked : Bool) : Persistent (apply.uberKVL ua E Ch ci L tracked) := by
  unfold apply.uberKVL; infer_instance

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The `UberApplier` `ua`'s KV contract at the latest state** (step 6 of the auth-mode merge,
2026-10-30; persistent): `ua` is the uber-applier `p`, whose `Apply` method has
`uberApplier.Apply.kvSpecL`'s triple at the base chain's KV triples `ci` and the latest-state
family `L` (what `uberKVL` gives with that triple, `uberKVC_of`). In the method form
`apply.Apply.spec` calls it in. (Strict M1, 2026-11-06: at `Apply.kvSpecL`'s restated resources.) (Lease timing S5
stage B, ledger 2026-12-07) With the claim half and the lease-primary resource, as `uberApplier.Apply.kvSpecL`. -/
def apply.uberKVC (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) (tracked : Bool := false) : IProp GF :=
  iprop(∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
    □ ∀ (x : apply.ApplyKV) (r : Loc) (rq : apply.IRRModel) (skip v3 : Bool) (F : mvcc.Log)
      (Pre Q Post : IProp GF) (rs : apply.RestM) (hs : List auth.AuthState) (T : List w64) (cl : w64) (cap : Bool),
    {{ apply.irrWrapperFullIs r rq skip ∗ apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPreRev tracked v3 E Ch x.chain rq x.log T (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T)) Pre Q Post cl apply.bkRd ∗
        apply.certPreVW v3 E x.chain rq x.log (fun oc => And (Not (apply.claimSkips cl rq v3))
          (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T) oc)) ∗
        ⌜apply.rqOk E.lm x.log rq ∧ apply.dispatchOk E.authOn rq⌝ ∗
        ⌜(E.lg = true → ¬ apply.claimSkips cl rq v3 → apply.capFree cap rq → apply.winTgtL E.authMode hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log E.win T) ∧
          (E.lg = false → E.win = none)⌝ ∗
        ⌜skip = true → rq.txn.isSome = true⌝ ∗ srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗
        E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
        apply.ltHalf E T ∗ apply.revokeOwn E rq ∗ L hs ∗
        ⌜x.chain = apply.alarmChain E.authOn cap false ∧ apply.authKVKind (apply.dispatchKind rq) = true ∧
        apply.revokeGate tracked v3 E rq cl⌝ ∗
        apply.claimHalf E cl ∗ apply.lrOwn E }}
      (App (App (Val (p @!! go.GoType.PointerType uberApplier.ty @!! go!"Apply")) (Val #r)) (Val #v3))
    {{ (ar : Loc), RET #ar; apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ apply.revokeOwn E rq ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
        apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
        apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out T) ∗
        E.RO (apply.revokeRestA T rq v3 out (apply.restOut rq v3 out rs)) ∗ apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o skip) ∧
          apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗
        apply.applyAuthRes E.authMode x.chain rq v3 out ∗ L hs ∗
        ⌜∀ o, out = .dispatched o skip → v3 = true →
          apply.capOut cap rq (apply.kvOutLCl E.authMode cl hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log) o⌝ ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
        apply.putWhyAr E.authMode hs (auth.authInfoM (apply.principalOf rq)) rq ar out }})

instance apply.uberKVC_persistent (ua : GoInterface) (E : apply.AEnv GF) (Ch : apply.KChan GF) (ci : apply.Chain)
    (L : List auth.AuthState → IProp GF) (tracked : Bool) : Persistent (apply.uberKVC ua E Ch ci L tracked) := by
  unfold apply.uberKVC; infer_instance

/-- **`apply.Apply(lg, e, ua, w, shouldApplyV3)` on a KV entry with no alarm set or a `NOSPACE` one (`cap`), the verdict at
the latest state** (see the file header): `Apply.spec`'s triple with the uber-applier's base KV
triples at the latest state (`uberKVL`), the current chain the base one, the latest-state resource
`L hs`; besides `Apply.spec`'s postcondition,
`L hs` back and, for a dispatched and applied request, its outcome decided at the latest state
for its principal (`kvOutL` at `principalOf rq`). (Strict M1, 2026-11-06: the apply thread's KV
resources as `uberApplier.Apply.spec` takes them, `kvOwnPre` with the contract at `kvBk`'s backend,
in place of the hook's triple, `Pre`, `applyKV` and `storeWT`; the floor `kvLogLb`; the thread's
token in and back with a reader token of the backend.) (Lease timing S5 stage B, ledger 2026-12-07) With the claim
half and the lease-primary resource (`uberKVC`'s). -/
abbrev apply.Apply.kvSpecL (tracked : Bool := false) : Prop :=
  ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (ci : apply.Chain) (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (T : List w64) (cl : w64) (cap : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberKVC ua E Ch ci L tracked ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      (∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
        apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPreRev tracked v3 E Ch x.chain rq x.log T (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T)) Pre Q Post cl apply.bkRd ∗ apply.cmpOwn E x.crev Ch.loan) ∗
      apply.certPreVW v3 E x.chain rq x.log (fun oc => And (Not (apply.claimSkips cl rq v3))
        (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T) oc)) ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq⌝ ∗ ⌜(E.lg = true → ¬ apply.claimSkips cl rq v3 → apply.capFree cap rq → apply.winTgtL E.authMode hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log E.win T) ∧
          (E.lg = false → E.win = none)⌝ ∗
      srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗
      E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.ltHalf E T ∗ apply.revokeOwn E rq ∗ L hs ∗
      ⌜x.chain = apply.alarmChain E.authOn cap false ∧ apply.authKVKind (apply.dispatchKind rq) = true ∧
        apply.revokeGate tracked v3 E rq cl⌝ ∗
      apply.claimHalf E cl ∗ apply.lrOwn E }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗
      apply.applyTok E ∗ apply.bkRTOf E ∗
      RD ∗ E.FS ∗ apply.revokeOwn E rq ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV E Ch ua x' ∗
        apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out T) ∗
        E.RO (apply.revokeRestA T rq v3 out (apply.restOut rq v3 out rs)) ∗ apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧ apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        L hs ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true →
          apply.capOut cap rq (apply.kvOutLCl E.authMode cl hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log) o⌝ ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
        apply.putWhyAr E.authMode hs (auth.authInfoM (apply.principalOf rq)) rq ar out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }}

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`uberKVL` gives `uberKVC`** with the uber-applier's `kvSpecL`. -/
theorem apply.uberKVC_ofAt (tracked : Bool) (hUA : apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG) tracked)
    (ua : GoInterface) (E : apply.AEnv GF) {Ch : apply.KChan GF} (ci : apply.Chain) (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberKVL ua E Ch ci L tracked ⊢ apply.uberKVC ua E Ch ci L tracked := by
  iintro ⟨#Hpkg, #H⟩
  iunfold apply.uberKVL at H
  icases H with ⟨%p, %opts, %Hua, #Hu, %base, #Hb, #Hbk⟩
  iunfold apply.uberKVC
  iexists p
  isplitr
  · ipureintro; exact Hua
  iintro !> %x %r %rq %skip %v3 %F %Pre %Q %Post %rs %hs %T %cl %cap
  wp_start_folded as ⟨#Hwr, Hown, Hkv, Hcp, %Hp1, %Hpw, %Hp2, HF, Htt, HFS, HSp, HRO, HLt, Hrv, HL, %Hx, Hcl, Hlr⟩
  wp_apply (hUA E Ch p opts x r rq skip v3 F Pre Q Post rs ci L hs T cl cap)
      $$ [Hown Hkv Hcp HF Htt HFS HSp HRO HLt Hrv HL Hcl Hlr] as %ar HQ
  · iframe # Hown Hkv Hcp HF Htt HFS HSp HRO HLt Hrv HL Hcl Hlr
    isplitr
    · ipureintro; exact Hp1
    isplitr
    · ipureintro; exact Hpw
    isplitr
    · ipureintro; exact Hp2
    ipureintro; exact Hx
  iapply HΦ; iexact HQ

theorem apply.uberKVC_of (hUA : apply.uberApplier.Apply.kvSpecL (GF := GF) (hG := hG))
    (ua : GoInterface) (E : apply.AEnv GF) {Ch : apply.KChan GF} (ci : apply.Chain) (L : List auth.AuthState → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberKVL ua E Ch ci L ⊢ apply.uberKVC ua E Ch ci L :=
  apply.uberKVC_ofAt false hUA ua E ci L

/-- **`Apply.kvSpecL` from `Apply.spec`**: the method contract is `uberKVC`'s. -/
theorem apply.Apply.wp_kvLAt (tracked : Bool) (hA : apply.Apply.spec (GF := GF) (hG := hG)) :
    apply.Apply.kvSpecL (GF := GF) (hG := hG) tracked := by
  intro lg e m ua w v3 E Ch Pre Q Post x rq id RD K G ot F rs ci L hh T cl cap
  wp_start_folded as ⟨#Hfor, #Hwok, HRD, HK, #Hlg, #He, Hkv, #Hcp, %Hprem, %Hwin, #HF, Htt, HFS, HSp, HRO, HLt, Hrv, HL, %Hx, Hcl, Hlr⟩
  obtain ⟨Hdec, Hid, Hrq, Hdk⟩ := Hprem
  iunfold apply.uberKVC at Hfor
  icases Hfor with ⟨%p, %Hua, #Htr⟩
  icases Hkv with ⟨%p', %Hua', Hown, Hkv, Hco⟩
  subst Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua'
  subst this
  wp_apply (hA lg e m (interface.mkOk (go.GoType.PointerType uberApplier.ty) #p) w v3 rq id RD K G ot
      iprop(apply.uberOwn E Ch p x.chain ∗ apply.kvOwnPreRev tracked v3 E Ch x.chain rq x.log T (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hh (auth.authInfoM (apply.principalOf rq)) ci rq x.log T)) Pre Q Post cl apply.bkRd ∗ apply.applyTok E ∗ E.FS ∗
        (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗ apply.ltHalf E T ∗
        apply.revokeOwn E rq ∗ L hh ∗ apply.claimHalf E cl ∗ apply.lrOwn E)
      (fun sk ar => iprop(apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ apply.applyTok E ∗ apply.bkRTOf E ∗ E.FS ∗ apply.revokeOwn E rq ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut),
        apply.uberOwn E Ch p x'.chain ∗ apply.kvOwn E x'.log ∗
        apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out T) ∗
        E.RO (apply.revokeRestA T rq v3 out (apply.restOut rq v3 out rs)) ∗ apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧ (out = .rejected ∨ ∃ o, out = .dispatched o sk) ∧
          apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.resTrace ar ∗ apply.applyResultIs rq v3 x.log ar out ∗
        apply.applyAuthRes E.authMode x.chain rq v3 out ∗ L hh ∗
        ⌜∀ o, out = .dispatched o sk → v3 = true →
          apply.capOut cap rq (apply.kvOutLCl E.authMode cl hh (auth.authInfoM (apply.principalOf rq)) ci rq x.log) o⌝ ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
        apply.putWhyAr E.authMode hh (auth.authInfoM (apply.principalOf rq)) rq ar out)))
      $$ [HRD HK Hown Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr] as %ar %id' ⟨HRD, %Hid', Hout⟩
  · iframe # HRD HK Hown Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr
    isplitr
    · ipureintro; exact ⟨Hdec, Hid⟩
    iexists ⟨go.GoType.PointerType uberApplier.ty, #p⟩
    isplitr
    · ipureintro; rfl
    iintro !> %r %sk
    wp_start_folded as ⟨#Hwr, %Hskt, Hown, Hkv, Htt, HFS, HSp, HRO, HLt, Hrv, HL, Hcl, Hlr⟩
    wp_apply Htr $$ %x %r %rq %sk %v3 %F %Pre %Q %Post %rs %hh %T %cl %cap
        [Hown Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr] as %ar HQ
    · iframe # Hown Hkv Htt HFS HSp HRO HLt Hrv HL Hcl Hlr
      ipureintro; exact ⟨⟨Hrq, Hdk⟩, Hwin, Hskt, Hx⟩
    iapply HΦ; iexact HQ
  subst Hid'
  icases Hout with (⟨%sk, ⟨Hcl, Hlr, Htt, Hrt, HFS, Hrv, %x', %out, Hown, Hkv, HPP, HLt, HRO, Hra, %Hst, Htr, Hres, #Hauth, HL, %HXo, %HXe, #HpR⟩, Hwv⟩ |
    ⟨%Hnil, HG, Hown, Hkv, Htt, HFS, HSp, HRO, HLt, Hrv, HL, Hcl, Hlr⟩)
  · ihave ⟨#Hok, Hres⟩ := apply.applyResultIs_resultErrOk rq v3 x.log ar out $$ Hres
    iapply HΦ
    iframe Hcl Hlr Htt Hrt HRD HFS Hrv
    iframe Hok Htr
    isplitr
    · ipureintro; rfl
    iexists x', out
    iframe Hres HRO Hauth HLt Hra HPP
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p
      rw [apply.applyStepCl_crev_nonCmp cl rq v3 x x' out (fun h => by simp [apply.authKVKind, apply.isKVKind, h] at Hx) Hst.1]
      iframe Hown Hkv Hco; ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨Hst.1, Hst.2.2⟩
    iframe HL
    isplitr
    · ipureintro
      intro o b hb hv
      exact HXo o (apply.dispatched_skip Hst.2.1 hb) hv
    isplitr
    · ipureintro; exact HXe
    isplitl []
    · iexact HpR
    icases Hwv with (%Hsk | HG)
    · ileft; ipureintro
      rcases Hst.2.1 with h | ⟨o, h⟩ <;> subst h <;> simp [apply.ApplyOut.waived, Hsk]
    · iright; iexact HG
  · obtain ⟨Har, hns⟩ := Hnil
    subst Har
    ihave ⟨Hkv, Hrt, HPre⟩ := apply.kvOwnPreRev_kvOwn tracked v3 E _ _ _ x.log _ Pre Q Post $$ Hkv
    iapply HΦ
    rw [apply.claimNext_other (fun h => by simp [apply.authKVKind, apply.isKVKind, h] at Hx)]
    iframe Hcl Hlr Htt Hrt HRD HFS Hrv
    isplitr
    · iunfold apply.resultErrOk; ileft; ipureintro; rfl
    isplitr
    · iapply apply.resTrace_null
    isplitr
    · ipureintro; rfl
    iexists x, .skipped
    simp only [apply.applyResultIs, apply.restOut, apply.revokeIdsA, apply.revokeRestA, apply.opAnsRA]
    iframe HRO HLt
    isplitl [Hown Hkv Hco]
    · iunfold apply.applyKV; iexists p; iframe Hown Hkv Hco; ipureintro; rfl
    isplitl [HPre]
    · iapply (apply.cPost_of_pre _ _ _ _
        (apply.applyNoEff_skipped (T := T) (rs := rs) (by simp [apply.applyStep, hns])))
      iexact HPre
    isplitr
    · itrivial
    isplitr
    · ipureintro
      refine ⟨apply.applyStepCl_of (apply.not_claimSkips_noSide Hrq hns) ?_, ?_⟩ <;>
        simp [apply.applyStep, apply.applyFloorOk, hns]
    isplitr
    · itrivial
    isplitr
    · simp only [apply.applyAuthRes]; itrivial
    iframe HL
    isplitr
    · ipureintro; intro o b hb; cases hb
    isplitr
    · ipureintro; intro o b hb; cases hb
    isplitl []
    · iapply (apply.putWhyAr_ne _ _ _ _ _ _ (fun _ h => by cases h))
    iright; iexact HG

theorem apply.Apply.wp_kvL (hA : apply.Apply.spec (GF := GF) (hG := hG)) :
    apply.Apply.kvSpecL (GF := GF) (hG := hG) :=
  apply.Apply.wp_kvLAt false hA

end proof

end EtcdGrove
end Perennial
