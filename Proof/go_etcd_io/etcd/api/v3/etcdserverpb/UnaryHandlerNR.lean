/-
**The run chain's no-refusal copies** (kvnr item 3, 2026-12-10; for `Serve_dist.kvNR.law`): the
contracts of `InvGrpcBase.lean` (`grpcHandlerOkMd`, `grpcMethodOkMd`, `srvInterceptorsOk`) with an error
that is `nil` or has no refusal's description (`notDescIn refusalDescs`, as `grpcRunNRMd`), and their
lemmas: the interceptor chain (`srvChainWP_of_nr`, from `srvChainWP_of_ok`), a generated unary handler
(`wp_unaryHandlerOwnNRMd`, from `wp_unaryHandlerOwnMd`, at the owning contract `grpcHandlerOwnNRMd`, hServe
G4′ 2026-12-12, for `Compact`; `wp_unaryHandlerNRMd` from it), the slots, and the pools' adapter
(`grpcRunNRMd_of_pools`, from `grpcRunOkMd_of_pools`). Each proof is its original's, the extra
conjunct carried along. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerLemmas
public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An error that is no refusal** (persistent): `nil`, or one whose description is none of
`refusalDescs` (`grpcRunNRMd`'s conjunct). -/
abbrev errNR (err : GoInterface) : IProp GF :=
  iprop(⌜err = GoInterface.nil⌝ ∨
    go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err)

/-- **A service method `h` meets the metadata-indexed `Spec` with `S` and returns no refusal**
(persistent): `grpcHandlerOkMd`, the error `errNR`. -/
def grpcHandlerNRMd {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF) (Spec : GrpcSpecMd Req Rep) :
    IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (r : Loc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗
        grpcSpecAt Spec ci m Φ Ψe }}
      (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ srvOutOk Rep.ty resp err ∗ errNR err }})

instance grpcHandlerNRMd_persistent {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) : Persistent (grpcHandlerNRMd h S Spec) := by
  unfold grpcHandlerNRMd; infer_instance

/-- A method that never refuses meets its spec. -/
theorem grpcHandlerNRMd_ok {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) : grpcHandlerNRMd h S Spec ⊢ grpcHandlerOkMd h S Spec := by
  iintro #Hh
  unfold grpcHandlerOkMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  iunfold grpcHandlerNRMd at Hh
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iintro %resp %err ⟨HS, Hok, Ho, #Hse, -⟩
  iapply HΨ
  iframe
  iexact Hse

/-- `grpcHandlerOkMd_slot`'s, for `grpcHandlerNRMd`. -/
theorem grpcHandlerNRMd_slot {Req Rep : ProtoMsg GF} (h : val) (S S' F : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcHandlerNRMd h S Spec ⊢ grpcHandlerNRMd h S' Spec := by
  iintro #Hh
  unfold grpcHandlerNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS', #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS HSpec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- **A service method `h` that writes its request meets the metadata-indexed `Spec` with `S` and
returns no refusal** (persistent; I-N, the serving path's answers; hServe G4′, 2026-12-12, for
`Compact`): `grpcHandlerOwnOkMd`, the error `errNR`. -/
def grpcHandlerOwnNRMd {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF) (Spec : GrpcSpecMd Req Rep) :
    IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (r : Loc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗ Req.recvOwn r m ∗
        grpcSpecAt Spec ci m Φ Ψe }}
      (App (App (Val h) (Val #(GoInterface.ok ci))) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ srvOutOk Rep.ty resp err ∗ errNR err }})

instance grpcHandlerOwnNRMd_persistent {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) : Persistent (grpcHandlerOwnNRMd h S Spec) := by
  unfold grpcHandlerOwnNRMd; infer_instance

/-- A method that does not write its request meets the owning contract (`grpcHandlerOkMd_own`'s). -/
theorem grpcHandlerNRMd_own {Req Rep : ProtoMsg GF} (h : val) (S : IProp GF)
    (Spec : GrpcSpecMd Req Rep) : grpcHandlerNRMd h S Spec ⊢ grpcHandlerOwnNRMd h S Spec := by
  iintro #Hh
  unfold grpcHandlerOwnNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS, #Hctx, #Hrc, #Hr, -, HSpec⟩ HΨ
  iunfold grpcHandlerNRMd at Hh
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS HSpec] HΨ
  iframe; iframe #

/-- `grpcHandlerNRMd_slot`'s, for `grpcHandlerOwnNRMd`. -/
theorem grpcHandlerOwnNRMd_slot {Req Rep : ProtoMsg GF} (h : val) (S S' F : IProp GF)
    (Spec : GrpcSpecMd Req Rep) (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcHandlerOwnNRMd h S Spec ⊢ grpcHandlerOwnNRMd h S' Spec := by
  iintro #Hh
  unfold grpcHandlerOwnNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨HS', #Hctx, #Hrc, #Hr, Ho, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r [HS Ho HSpec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- **The method handler `mh` with `srv`, under the chain `ics`, meets `Spec` with `S` and returns
no refusal** (persistent): `grpcMethodOkMd`, the error `errNR`. -/
def grpcMethodNRMd {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface) (ics : List GoFunc)
    (S : IProp GF) (Spec : GrpcSpecMd Req Rep) : IProp GF :=
  iprop(∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
    {{ S ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ grpcDecOk dec Req m ∗ grpcSrvChainAll ics ui ∗
        grpcSpecAt Spec ci m Φ Ψe }}
      (methodHandlerCall mh #srv #(GoInterface.ok ci) dec ui)
    {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
          ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ errNR err }})

instance grpcMethodNRMd_persistent {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (S : IProp GF) (Spec : GrpcSpecMd Req Rep) :
    Persistent (grpcMethodNRMd mh srv ics S Spec) := by
  unfold grpcMethodNRMd; infer_instance

/-- `grpcMethodOkMd_slot`'s, for `grpcMethodNRMd`. -/
theorem grpcMethodNRMd_slot {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (S S' F : IProp GF) (Spec : GrpcSpecMd Req Rep)
    (h1 : S' ⊢ S ∗ F) (h2 : S ∗ F ⊢ S') :
    grpcMethodNRMd mh srv ics S Spec ⊢ grpcMethodNRMd mh srv ics S' Spec := by
  iintro #Hh
  unfold grpcMethodNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HS', #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave ⟨HS, HF⟩ := h1 $$ HS'
  iapply Hh $$ %m %Φ %Ψe %ci %cd %dec %ui [HS HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, Hres⟩
  iapply HΨ
  iframe Hres
  iapply h2
  iframe

/-- **Each interceptor of `ics` is transparent and refuses nothing, with its resource in `Rs`, for
requests with `Q`** (persistent): `srvInterceptorsOk` with `srvInterceptorNR`. -/
def srvInterceptorsNR (Q : GoInterface → IProp GF) : List GoFunc → List (IProp GF) → IProp GF
  | [], [] => iprop(True)
  | ic :: ics, R :: Rs => iprop(srvInterceptorNR ic R Q ∗ srvInterceptorsNR Q ics Rs)
  | _, _ => iprop(⌜False⌝)

instance srvInterceptorsNR_persistent (Q : GoInterface → IProp GF) (ics : List GoFunc)
    (Rs : List (IProp GF)) : Persistent (srvInterceptorsNR Q ics Rs) := by
  induction ics generalizing Rs with
  | nil => cases Rs <;> (unfold srvInterceptorsNR; infer_instance)
  | cons ic ics ih =>
    cases Rs with
    | nil => unfold srvInterceptorsNR; infer_instance
    | cons R Rs => unfold srvInterceptorsNR; have := ih Rs; infer_instance

/-- **A chain of interceptors that refuse nothing runs the handler or fails without a refusal**
(`srvChainWP_of_ok`'s, the early error's continuation also given `notDescIn refusalDescs`). -/
theorem srvChainWP_of_nr (R : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF)) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (req : GoInterface) (info : Loc) (h : GoFunc)
    (Ψ : val → IProp GF) (Q : GoInterface → IProp GF) :
    srvInterceptorsNR Q ics Rs ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗
      srvInfoIs info ∗ srvInfoUtf8 info ∗ □ Q req ∗
      ((([∗list] R ∈ Rs, R) -∗ WP (srvHandlerCall h #(GoInterface.ok ci) #req)
          {{ v, ∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗
            ([∗list] R ∈ Rs, R) ∗ (([∗list] R ∈ Rs, R) -∗ Ψ v) }}) ∧
        (([∗list] R ∈ Rs, R) -∗ ∀ err : GoInterface,
          notHandlerErr err -∗
          go_etcd_io.etcd.cache.v3.srvErrOk err -∗
          go_etcd_io.etcd.cache.v3.notDescIn go_etcd_io.etcd.cache.v3.refusalDescs err -∗
          Ψ (PairV #GoInterface.nil #err))) ⊢
    srvChainWP R #info ics h #(GoInterface.ok ci) #req Ψ := by
  induction ics generalizing Rs Ψ with
  | nil =>
    cases Rs with
    | cons R0 Rs =>
      rw [show srvInterceptorsNR (GF := GF) Q [] (R0 :: Rs) = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | nil =>
      iintro ⟨-, HRs, -, -, -, -, -, H⟩
      unfold srvChainWP
      iintro HR
      icases H with ⟨H, -⟩
      ispecialize H $$ HRs
      iapply wp_wand_r
      isplitl [H]
      · iexact H
      iintro %v ⟨%resp, %err, -, -, -, HRs, HΨ⟩
      iframe HR
      iapply HΨ $$ HRs
  | cons ic ics ih =>
    cases Rs with
    | nil =>
      rw [show srvInterceptorsNR (GF := GF) Q (ic :: ics) [] = iprop(⌜False⌝) from rfl]
      iintro ⟨%H, -⟩; exact H.elim
    | cons R0 Rs =>
      rw [show srvInterceptorsNR (GF := GF) Q (ic :: ics) (R0 :: Rs) =
        iprop(srvInterceptorNR ic R0 Q ∗ srvInterceptorsNR Q ics Rs) from rfl]
      iintro ⟨⟨#Hic, #Hoks⟩, HRs, #Hctx, #Hrc, #Hinfo, #Hu, #HQ, H⟩
      ihave ⟨HR0, HRs⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0)
        (xs := Rs)).1 $$ HRs
      unfold srvChainWP
      iintro %h' #Hh' HR
      iunfold srvInterceptorNR at Hic
      iapply Hic $$ HR0 Hctx Hrc Hinfo Hu HQ
      isplit
      · iintro HR0'
        iapply wp_wand_r
        isplitl [H HRs HR0' HR]
        · iapply Hh' $$ %_ %_ %(fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ R0 ∗ (R0 -∗ Ψ v))) [H HRs HR0'] HR
          iapply (ih Rs (fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
            go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ R0 ∗ (R0 -∗ Ψ v))))
          iframe #
          iframe HRs
          isplit
          · icases H with ⟨H, -⟩
            iintro HRs'
            ihave HRR := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0)
              (xs := Rs)).2 $$ [HR0' HRs']
            · iframe
            ispecialize H $$ HRR
            iapply (wp_mono (Φ := fun v => iprop(∃ resp err : GoInterface, ⌜v = PairV #resp #err⌝ ∗
              go_etcd_io.etcd.cache.v3.srvErrOk err ∗ EtcdPb.respLogOk resp ∗ ([∗list] R ∈ R0 :: Rs, R) ∗
              (([∗list] R ∈ R0 :: Rs, R) -∗ Ψ v)))) $$ H
            iintro %v ⟨%resp, %err, %Hv, #Hse, #Hlr, HRR, HΨ⟩
            ihave ⟨HR2, HRs2⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0)
              (xs := Rs)).1 $$ HRR
            iexists resp, err
            isplitr
            · ipureintro; exact Hv
            iframe Hse Hlr
            iframe HRs2
            iintro HRs3
            iexists resp, err
            isplitr
            · ipureintro; exact Hv
            iframe Hse Hlr
            iframe HR2
            iintro HR3
            iapply HΨ
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0) (xs := Rs)).2
            iframe
          · icases H with ⟨-, H⟩
            iintro HRs' %err #Herr #Hse #Hnr
            iexists GoInterface.nil, err
            isplitr
            · ipureintro; rfl
            iframe Hse
            isplitr
            · iapply EtcdPb.respLogOk_none
            iframe HR0'
            iintro HR3
            iapply H $$ [HR3 HRs'] %err Herr Hse Hnr
            iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0) (xs := Rs)).2
            iframe
        iintro %v ⟨HR, %resp, %err, %Hv, #Hse, #Hlr, HR0, HΨ⟩
        iexists resp, err
        isplitr
        · ipureintro; exact Hv
        iframe Hse Hlr
        iframe HR0
        iintro HR0
        iframe HR
        iapply HΨ $$ HR0
      · icases H with ⟨-, H⟩
        iintro HR0' %err #Herr #Hse #Hnr
        iframe HR
        iapply H $$ [HR0' HRs] %err Herr Hse Hnr
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => R) (x := R0) (xs := Rs)).2
        iframe

/-- `grpcRunOkMd_mono_upd`'s, for `grpcRunNRMd`. -/
theorem grpcRunNRMd_mono_upd {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (Spec Spec' : GrpcSpecMd Req Rep)
    (h : ∀ md m Φ Ψe, Spec' md m Φ Ψe ⊢ |==> Spec md m Φ Ψe) :
    grpcRunNRMd mh srv ics Spec ⊢ grpcRunNRMd mh srv ics Spec' := by
  iintro #Hm
  unfold grpcRunNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  ihave HSpec := (grpcSpecAt_mono_upd Spec Spec' h ci m Φ Ψe) $$ HSpec
  imod HSpec
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch HSpec] HΨ
  iframe

/-- `grpcRunOkMd_of_pools`'s, for `grpcMethodNRMd` and `grpcRunNRMd`. -/
theorem grpcRunNRMd_of_pools {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep) (R₁ R₂ R₃ : IProp GF)
    (N₁ N₂ N₃ : Namespace) (γ₁ γ₂ γ₃ : GName) (HT : 5 ≤ threadBound GF) :
    □ grpcMethodNRMd mh srv ics iprop(levelTok 0 ∗ R₁ ∗ R₂ ∗ R₃) Spec ∗
      threadPool.isThreadPoolL N₁ 1 γ₁ R₁ ∗ threadPool.isThreadPoolL N₂ 2 γ₂ R₂ ∗
      threadPool.isThreadPoolL N₃ 3 γ₃ R₃ ⊢
    grpcRunNRMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hp1, #Hp2, #Hp3⟩
  iunfold grpcMethodNRMd at Hm
  unfold grpcRunNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨Htok, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  icases (threadTokBelowTop_levels0123 (GF := GF) HT).1 $$ Htok with ⟨H0, H1, H2, H3, H4⟩
  imod threadPool.borrowL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 H1] with ⟨HR1, Hl1⟩
  · iframe; iframe #
  imod threadPool.borrowL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 H2] with ⟨HR2, Hl2⟩
  · iframe; iframe #
  imod threadPool.borrowL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 H3] with ⟨HR3, Hl3⟩
  · iframe; iframe #
  ihave HR : iprop(▷ (R₁ ∗ R₂ ∗ R₃)) $$ [HR1 HR2 HR3]
  · inext; iframe
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HR with HR
  iapply wp_fupd
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [H0 HR Hctx Hrc Hd Hch HSpec]
  · iframe
  inext
  iintro %resp %err ⟨⟨H0, HB1, HB2, HB3⟩, Hok, Herr, Hsrv, Hnr⟩
  imod threadPool.giveBackL N₁ 1 γ₁ R₁ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp1 Hl1 HB1] with H1
  · iframe; iframe #
  imod threadPool.giveBackL N₂ 2 γ₂ R₂ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp2 Hl2 HB2] with H2
  · iframe; iframe #
  imod threadPool.giveBackL N₃ 3 γ₃ R₃ ⊤ (fun _ _ => CoPset.mem_full) $$ [Hp3 Hl3 HB3] with H3
  · iframe; iframe #
  imodintro
  iapply HΨ
  unfold callerSupplied
  iframe
  iapply (threadTokBelowTop_levels0123 (GF := GF) HT).2
  iframe

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [grpc_sem : google_golang_org.grpc.Assumptions]

/-- **A generated unary handler `h` of a method that may write its request returns no refusal**
(`wp_unaryHandlerOwnMd`'s, at `grpcHandlerOwnNRMd` and `srvInterceptorsNR`): `dec`'s error is none (`grpcDecOk`), an interceptor's
early error none (`srvInterceptorNR`), and the method's none (`grpcHandlerNRMd`). -/
theorem wp_unaryHandlerOwnNRMd (h : GoString) (srvTy reqTy repTy : go.GoType) (meth fullMethod : GoString)
    {elems : List go.InterfaceElem} [go.UnderlyingDirectedEq srvTy (go.InterfaceType elems)]
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V reqTy]
    [FuncUnfold h [] (unaryHandlerImpl srvTy reqTy repTy meth fullMethod)]
    {pkg : GoString} [IsPkgInit (IProp GF) pkg]
    (hfm : utf8Valid fullMethod) :
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = reqTy → Rep.ty = repTy →
  go.typeSetContains srv.ty srvTy = true →
  {{ isPkgInit (PROP := IProp GF) pkg ∗
      (□ ∀ l : Loc, l ↦ (zero_val V) -∗ Req.blank l) ∗
      grpcHandlerOwnNRMd #(methods srv.ty meth srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
      srvInterceptorsNR Q ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType reqTy) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! h) #(GoInterface.ok srv) #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ errNR err }} := by
  intro Req Rep Spec srv S ics Rs Q m Φ' Ψe ci cd dec ui hReq hRep hsrv
  wp_start as ⟨#Hblank, #Hh, #Hics, #HQ, HS, HRs, #Hctx, #Hrc, Hdec, #Hchain, HSpec⟩
  wp_auto
  ihave Hb := Hblank $$ %«$r0_ptr» «$r0»
  ihave Hdec' := grpcDecOk_ty dec Req m _ hReq $$ Hdec
  ihave Hd2 := Hdec' $$ %«$r0_ptr»
  wp_bind (App (Val #dec) _)
  iapply Hd2 $$ Hb
  inext
  iintro %err Herr
  icases Herr with (⟨%Herr, #Hr, Ho⟩ | ⟨-, #Hnh, #Hse0, #Hnr0⟩)
  all_goals try ihave #Hse := go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk _ $$ Hse0
  · subst Herr
    wp_auto
    wp_if_destruct
    · simp only [hsrv]
      wp_auto
      iunfold grpcHandlerOwnNRMd at Hh
      wp_bind (App (App (Val _) (Val #(GoInterface.ok ci))) (Val #«$r0_ptr»))
      iapply Hh $$ %m %Φ' %Ψe %ci %cd %«$r0_ptr» [HS HRs HSpec Ho]
      · iframe; iframe #
      inext
      iintro %resp %err' ⟨⟨HS, HRs⟩, Hres, Herrd, #Hso, #Hnr⟩
      ihave #Hse := srvOutOk_err _ _ _ $$ Hso
      wp_auto
      iapply HΦ
      iframe
      iframe Hse Hnr
      iintro %Hnil
      ihave ⟨%m', Hm', HΦ'⟩ := Hres $$ %Hnil
      iexists resp, m'
      iframe
      ipureintro; rw [hRep]
    · cases ics with
      | nil =>
        iunfold grpcSrvChainAll at Hchain
        ihave Hchain := Hchain $$ %iprop(True)
        iunfold grpcSrvChain at Hchain
        icases Hchain with %Hc
        exact absurd Hc Hif
      | cons ic ics' =>
        iunfold grpcSrvChainAll at Hchain
        ihave #Hchain := Hchain $$ %iprop(True)
        iunfold grpcSrvChain at Hchain
        icases Hchain with ⟨-, #Hchain⟩
        iStructNamed «$r0»
        ipersist FullMethod
        ipersist srv
        ihave #HQr := HQ $$ Hr
        ihave #Hinfo : srvInfoIs (GF := GF) «$r0_ptr» $$ []
        · iunfold srvInfoIs
          iexists _
          iexact FullMethod
        ihave #Hu : srvInfoUtf8 (GF := GF) «$r0_ptr» $$ []
        · iunfold srvInfoUtf8
          iexists _
          iframe FullMethod
          ipureintro; exact hfm
        wp_bind (App (App (App (App (Val #ui) _) _) _) _)
        iapply wp_true_sep
        iapply Hchain $$ [-] []
        rotate_left
        · itrivial
        iapply srvChainWP_of_nr (Rs := Rs)
        iframe #
        iframe
        isplit
        · iintro HRs
          iunfold srvHandlerCall
          wp_auto
          simp only [hsrv]
          wp_auto
          iunfold grpcHandlerOwnNRMd at Hh
          wp_bind (App (App (Val _) (Val #(GoInterface.ok ci))) (Val _))
          iapply Hh $$ %m %Φ' %Ψe %ci %cd %_ [HS HRs HSpec Ho]
          · iframe; iframe #
          inext
          iintro %resp %err' ⟨⟨HS, HRs⟩, Hres, Herrd, #Hso, #Hnr⟩
          ihave #Hse := srvOutOk_err _ _ _ $$ Hso
          ihave #Hlr := srvOutOk_resp _ _ _ $$ Hso
          wp_auto
          iexists _, _
          isplitr
          · ipureintro; rfl
          iframe Hse
          isplitr
          · rw [hRep]; iexact Hlr
          isplitl [HRs]
          · iexact HRs
          iintro HRs
          wp_auto
          iapply HΦ
          iframe
          iframe Hse Hnr
          iintro %Hnil
          ihave ⟨%m', Hm', HΦ'⟩ := Hres $$ %Hnil
          iexists resp, m'
          iframe
          ipureintro; rw [hRep]
        · iintro HRs %err' #Hnh' #Hse #Hnr
          ihave %Hne' := go_etcd_io.etcd.cache.v3.notDescIn_ne _ _ $$ Hnh'
          wp_auto
          iapply HΦ
          iframe
          iframe Hse
          isplitl
          · iintro %Hc
            exact absurd Hc Hne'
          isplitl
          · iapply handlerErrOut_not $$ Hnh'
          iright; iexact Hnr
  · ihave %Hne := go_etcd_io.etcd.cache.v3.notDescIn_ne _ _ $$ Hnh
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei =>
      wp_auto
      iapply HΦ
      iframe
      iframe Hse
      isplitl
      · iintro %Hc
        cases Hc
      isplitl
      · iapply handlerErrOut_not $$ Hnh
      iright; iexact Hnr0

/-- **A generated unary handler `h` returns no refusal** (`wp_unaryHandlerOwnNRMd`'s, for a method
that does not write its request, `grpcHandlerNRMd_own`). -/
theorem wp_unaryHandlerNRMd (h : GoString) (srvTy reqTy repTy : go.GoType) (meth fullMethod : GoString)
    {elems : List go.InterfaceElem} [go.UnderlyingDirectedEq srvTy (go.InterfaceType elems)]
    {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] [IntoValTyped (GF := GF) V reqTy]
    [FuncUnfold h [] (unaryHandlerImpl srvTy reqTy repTy meth fullMethod)]
    {pkg : GoString} [IsPkgInit (IProp GF) pkg]
    (hfm : utf8Valid fullMethod) :
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = reqTy → Rep.ty = repTy →
  go.typeSetContains srv.ty srvTy = true →
  {{ isPkgInit (PROP := IProp GF) pkg ∗
      (□ ∀ l : Loc, l ↦ (zero_val V) -∗ Req.blank l) ∗
      grpcHandlerNRMd #(methods srv.ty meth srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗
      srvInterceptorsNR Q ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType reqTy) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtx ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! h) #(GoInterface.ok srv) #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err ∗ errNR err }} := by
  intro Req Rep Spec srv S ics Rs Q m Φ' Ψe ci cd dec ui hReq hRep hsrv
  iintro %Φ ⟨#Pk, #Hb, #Hh, #Hics, #HQ, HS, HRs, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΦ
  ihave #Hh' := grpcHandlerNRMd_own _ iprop(S ∗ [∗list] R ∈ Rs, R) Spec $$ Hh
  iapply (wp_unaryHandlerOwnNRMd (V := V) (pkg := pkg) h srvTy reqTy repTy meth fullMethod hfm Req Rep
    Spec srv S ics Rs Q m Φ' Ψe ci cd dec ui hReq hRep hsrv) $$ [HS HRs HSpec Hdec] HΦ
  iframe; iframe #

end proof

end EtcdGrove
end Perennial
