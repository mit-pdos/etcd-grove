module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantCall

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

/-- The base grant method is persistent. The selected alarm wrappers
are recovered from the current applier's immutable shape. -/
def apply.grantFor (ua : GoInterface) (E : AEnv GF) : IProp GF :=
  iprop(∃ (p : Loc) (opts : ApplierOptions) (base : GoInterface),
    ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
    zapLoggerOk opts.Logger' ∗ structFieldRef uberApplier go!"lg" p ↦□ opts.Logger' ∗
    structFieldRef uberApplier go!"warningApplyDuration" p ↦□ opts.WarningApplyDuration' ∗
    structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗ apply.grantCall E (apply.baseChain E.authOn) base)

instance apply.grantFor_persistent (ua : GoInterface) (E : AEnv GF) :
    Persistent (apply.grantFor ua E) := by
  unfold apply.grantFor; infer_instance

/-- The lease writer lends the tied backend's tokens and one guarded close: the grant's, at a chain that lets it through
(`goes`, `grantGoes`; the capped chain refuses it before the lessor, `apply/capped.go:47`). -/
def apply.grantToks (goes : Bool) (E : AEnv GF) (g : LeaseGrantModel) (T : List w64)
    (rs : apply.RestM) (Pre Q Post : IProp GF) : IProp GF :=
  iprop(∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ apply.bkWT B ∗ apply.bkRT B ∗
    mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
    apply.grantClV goes E g T rs Q Post B)

theorem apply.grantToks_pack (E : AEnv GF) (g : LeaseGrantModel) (T : List w64)
    (rs : apply.RestM) (Pre Q Post : IProp GF) (log : mvcc.Log) (goes : Bool) :
    apply.kvOwn E log ∗ apply.grantToks goes E g T rs Pre Q Post ∗ Pre ⊢
    apply.mPreVRest goes E log Pre Q Post (apply.grantClV goes E g T rs Q Post) := by
  iintro ⟨Hk, Ht, HPre⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iunfold apply.kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
  iunfold apply.grantToks at Ht
  ihave ⟨Htie, Hwt, Hrt, Hc⟩ := Ht $$ %B Htie
  iunfold apply.mPreVRest
  iframe Hw Hll Hrd
  iexists B
  iframe Hmb Htk Hhk Htie Hwt Hrt
  cases goes
  · simp only [apply.cPreC, Bool.false_eq_true, ↓reduceIte]
    iexact HPre
  · simp only [apply.cPreC, ↓reduceIte]
    iframe HPre Hc

abbrev apply.Apply.specGrant : Prop :=
  ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (E : AEnv GF) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : IRRModel) (g : LeaseGrantModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (T U : List w64) (cl : w64),
    dispatchKind rq = .leaseGrant → rq.leaseGrant = some g →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.grantFor ua E ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.grantToks (grantGoes x.chain rq) E g T rs Pre Q Post ∗ Pre ∗ apply.applyKV E Ch ua x ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq⌝ ∗
      apply.grantPermRq E rq ∗ apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.grantFresh E rq U ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗ E.FS ∗ apply.ciSplit E Pre ∗
      E.RO rs ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.grantPayload E x.chain rq cl T }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #true))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ RD ∗ E.FS ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV E Ch ua x' ∗
        apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq true x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq true out (apply.grantIdsA rq true out T)) ∗
        apply.everOwn E (apply.grantIdsA rq true out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRestA T rq true out
          (apply.grantRestA t rq true out (apply.restOut rq true out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq true T out⌝ ∗ apply.grantResA E rq out ar ∗
        apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq true x x' out ∧ apply.applyFloorOk rq true F x.log out⌝ ∗
        apply.applyResultIs rq true x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq true out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }}

end defs
end EtcdGrove
end Perennial
