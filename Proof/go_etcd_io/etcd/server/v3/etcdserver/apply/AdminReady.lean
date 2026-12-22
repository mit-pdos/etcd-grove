module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminCall

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- A refused entry and a skipped entry return the same resources. The
permission check can borrow the reader even when no store method is called. -/
theorem adminReady_skip (E : AEnv GF) (p : Loc) (rq : IRRModel)
    (log : mvcc.Log) (Pre Post W : IProp GF) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (AG : Prop) :
    Pre ∗ kvOwn E log ∗ bkRTOf E ⊢ adminReady E p rq false log Pre Post W γa hs Own AG := by
  iintro Hr
  iunfold adminReady
  iexists iprop(Pre ∗ kvOwn E log ∗ bkRTOf E)
  iframe Hr
  isplitr
  · iapply rdLend_kvOwn
  isplitr
  · iintro !> ⟨Hpre, Hkv, Hrt⟩; iframe
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro _ ⟨Hpre, Hkv, Hrt⟩; iframe

/-- Prepare exactly the method selected by the entry. The application
keeps S until its permission check passes. No lock is taken on rejection. -/
theorem adminReady_backend (E : AEnv GF) (Ch : KChan GF) (p : Loc) (opts : ApplierOptions)
    (rq : IRRModel) (log : mvcc.Log) (Pre Post W : IProp GF) (γa : auth.AuthNames)
    (hs : List auth.AuthState) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (AG : Prop) (S : IProp GF) (hq : ∀ ar, adminReqOf rq = some ar → ar.isStep)
    (hB : adminPassL E.authMode hs rq → ∀ pb : Loc,
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      backendIs E Ch pb ∗ structFieldRef applierV3backend go!"options" pb ↦□ opts ∗
      S ∗ Pre ∗ kvOwn E log ⊢
        adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb)
          W Own AG (adminReqOf rq) (needAdminPermission rq) γa hs log Pre Post) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberIs E Ch p opts ∗ S ∗ Pre ∗ kvOwn E log ∗ bkRTOf E ⊢
      adminReady E p rq true log Pre Post W γa hs Own AG := by
  iintro ⟨#Hpkg, #Hu, HS, Hpre, Hkv, Hrt⟩
  iunfold adminReady
  iexists iprop(Pre ∗ kvOwn E log ∗ bkRTOf E)
  isplitl [Hpre Hkv Hrt]
  · iframe
  isplitr
  · iapply rdLend_kvOwn
  isplitr
  · iintro !> ⟨Hpre, Hkv, Hrt⟩; iframe
  iintro %hp ⟨Hpre, Hkv, Hrt⟩
  iframe Hrt
  simp only [↓reduceIte]
  iapply adminCall_uberG E (Ch := Ch) W Own (fun _ => iprop(S ∗ Pre ∗ kvOwn E log)) p opts
    (fun a => adminCall_baseG hq E W Own _ opts a (hB hp)) $$ [HS Hpre Hkv]
  iframe Hpkg Hu HS Hpre Hkv

end Perennial.EtcdGrove.apply
