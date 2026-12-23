/- `connDialFactsOk`, `grpcConnCore` and `grpcConn` against their text at `lean` `7ccb147c2a1` (the `…Old` copies): the
new ones imply the old ones, so the new specs of `ClientConn.NewStream` and `ClientConn.Invoke` follow from the old ones.
Kept as text: no `lean_lib` builds it. To check it: put it at `Proof/google_golang_org/grpc/NewStreamWeaker.lean`
and build that module. -/
module

public import Spec.google_golang_org.grpc.ClientConn__NewStream
public import Spec.google_golang_org.grpc.ClientConn__Invoke

@[expose] public section
set_option linter.all false
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode
open google_golang_org.grpc (ClientConn dialOptions)
open google_golang_org.grpc.resolver (Target)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

def connDialFactsOkOld (d : dialOptions) : Prop :=
  insecureCredsIs d.copts'.TransportCredentials' ∧ d.copts'.CredsBundle' = GoInterface.nil ∧
    d.copts'.Dialer' = zero_val GoFunc ∧ d.copts'.StatsHandlers'.len = 0 ∧
    d.compressorV0' = GoInterface.nil ∧ d.dc' = GoInterface.nil

def grpcConnCoreOld (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) : IProp GF :=
  iprop(∃ (t : GoString) (pt : Target) (au : GoString) (d : dialOptions) (rb : GoInterface)
      (ctx : GoInterface) (cancel : GoFunc) (csm : Loc)
      (kp : google_golang_org.grpc.keepalive.ClientParameters) (pcs : List GoInterface)
      (S : IProp GF),
    structFieldRef ClientConn go!"target" conn ↦□ t ∗
    structFieldRef ClientConn go!"parsedTarget" conn ↦□ pt ∗
    structFieldRef ClientConn go!"authority" conn ↦□ au ∗
    structFieldRef ClientConn go!"dopts" conn ↦□ d ∗
    structFieldRef ClientConn go!"resolverBuilder" conn ↦□ rb ∗
    structFieldRef ClientConn go!"ctx" conn ↦□ ctx ∗
    structFieldRef ClientConn go!"cancel" conn ↦□ cancel ∗
    structFieldRef ClientConn go!"csMgr" conn ↦□ csm ∗
    structFieldRef ClientConn go!"keepaliveParams" conn ↦□ kp ∗
    ⌜ics.length ≤ 1 ∧ d.unaryInt' = unaryIntOf ics ∧ connDialFactsOkOld d⌝ ∗ d.callOptions' ↦*□ dopts ∗
    d.copts'.PerRPCCredentials' ↦*□ pcs ∗
    (⌜pcs = []⌝ ∨
      (∃ (pc : GoInterface) (Q : GrpcMd → IProp GF), ⌜pcs = [pc]⌝ ∗ perRPCCredsOk pc Ok Q ∗
        savedPredOwn γ.creds DFrac.discard (fun c => Q (credsMdOf c))) ∨
      ⌜2 ≤ pcs.length⌝) ∗
    grpcConnPin conn γ ∗ connBuilderOk rb pt addrs S ∗ csMgrOk csm ∗
    (∃ γm, sync.isMutex γm (structFieldRef ClientConn go!"idleMu" conn) (connIdleInv conn γ addrs S)) ∗
    connMuInv conn γ addrs ∗
    (∃ γm, sync.isMutex γm (structFieldRef ClientConn go!"lceMu" conn)
      iprop(∃ e : GoInterface, structFieldRef ClientConn go!"lastConnectionError" conn ↦ e)) ∗
    connCtxOk ctx cancel ∗ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc)

def grpcConnOld (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
    (Ok : IProp GF → Prop) : IProp GF :=
  iprop(∃ γ : GrpcConnNames, grpcConnCoreOld conn γ addrs ics dopts Ok ∗
    dghostVar γ.fresh DFrac.discard ())

theorem connDialFactsOk_old (d : dialOptions) (h : connDialFactsOk d) : connDialFactsOkOld d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem grpcConnCore_old (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) :
    grpcConnCore conn γ addrs ics dopts Ok ⊢ grpcConnCoreOld conn γ addrs ics dopts Ok := by
  unfold grpcConnCore grpcConnCoreOld
  iintro ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #H1, #H2, #H3, #H4, #H5, #H6,
    #H7, #H8, #H9, %Hi, #H10, #H11, #H12, #H13, #H14, #H15, #H16, #H17, #H18, #H19, #H20⟩
  iexists t, pt, au, d, rb, ctx, cancel, csm, kp, pcs, S
  iframe #
  isplitr
  · ipureintro; exact ⟨Hi.1, Hi.2.1, connDialFactsOk_old d Hi.2.2⟩
  icases H12 with (%h | #h | ⟨%h, -⟩)
  · ileft; ipureintro; exact h
  · iright; ileft; iexact h
  · iright; iright; ipureintro; exact h

theorem grpcConn_old (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
    (Ok : IProp GF → Prop) :
    grpcConn conn addrs ics dopts Ok ⊢ grpcConnOld conn addrs ics dopts Ok := by
  unfold grpcConn grpcConnOld
  iintro ⟨%γ, #H, #Hf⟩
  iexists γ
  iframe Hf
  iapply grpcConnCore_old $$ H

/-- `ClientConn.NewStream.spec` over the old connection predicate. -/
def NewStreamOld : Prop :=
  ∀ (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (Ok : IProp GF → Prop)
    (d : GrpcConnOpts) (ctx : GoInterface) (desc : Loc) (method : GoString) (opts : GoSlice)
    (Ψ : val → IProp GF),
  isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcConnOld conn addrs ics [] Ok ∗
      grpcConnOpts conn d ∗
      (∀ str : GoFunc, grpcStreamerOk streamCallOptsOk conn addrs Ok str -∗
        match d.streamIc with
        | none => WP (streamerCall str #ctx #desc #conn #method #opts) {{ Ψ }}
        | some si => WP (streamIcCall si #ctx #desc #conn #method str #opts) {{ Ψ }}) ⊢
    WP (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"NewStream"))
      (Val #ctx)) (Val #desc)) (Val #method)) (Val #opts)) {{ Ψ }}

/-- `ClientConn.Invoke.spec` over the old connection predicate. -/
def InvokeOld : Prop :=
  ∀ (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
    (Ok : IProp GF → Prop) (ctx : GoInterface) (method : GoString) (req reply : GoInterface)
    (opts : GoSlice) (vs : List GoInterface) (R : IProp GF) (Ψ : val → IProp GF),
  isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcConnOld conn addrs ics dopts Ok ∗
      opts ↦*□ vs ∗ ⌜Ok R⌝ ∗ R ∗
      (∀ (inv : GoFunc) (opts' : GoSlice), grpcInvokerOk conn addrs Ok inv -∗
        opts' ↦*□ (dopts ++ vs) -∗ chainWP R conn ics inv #ctx #method #req #reply #opts' Ψ) ⊢
    WP (App (App (App (App (App
      (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"Invoke"))
      (Val #ctx)) (Val #method)) (Val #req)) (Val #reply)) (Val #opts)) {{ v, R ∗ Ψ v }}

theorem newStream_weaker (h : NewStreamOld (GF := GF) (hG := hG)) :
    grpc.ClientConn.NewStream.spec (GF := GF) (hG := hG) := by
  intro conn addrs ics Ok d ctx desc method opts Ψ
  refine .trans ?_ (h conn addrs ics Ok d ctx desc method opts Ψ)
  exact sep_mono_right (sep_mono_left (grpcConn_old conn addrs ics [] Ok))

theorem invoke_weaker (h : InvokeOld (GF := GF) (hG := hG)) :
    grpc.ClientConn.Invoke.spec (GF := GF) (hG := hG) := by
  intro conn addrs ics dopts Ok ctx method req reply opts vs R Ψ
  refine .trans ?_ (h conn addrs ics dopts Ok ctx method req reply opts vs R Ψ)
  exact sep_mono_right (sep_mono_left (grpcConn_old conn addrs ics dopts Ok))

end defs

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.newStream_weaker
#print axioms Perennial.EtcdGrove.invoke_weaker
