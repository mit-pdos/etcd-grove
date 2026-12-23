/- The Lean half of `notes/axiom-review/grpc-server-options.md`: against the OLD `srvOptsSameBut` (whose whitelist had
`writeBufferSize`), the program `examples/axiomcx/srvwbuf`, which panics in Go, is proved panic-free from
`grpc.Server.Serve`'s axiom. Kept as text: no `lean_lib` builds it, and it does not go through on the present text.
To check it: at `lean` `0a93fbe78e4`, put this file at
`Proof/github_com/mit_pdos/etcd_grove/examples/axiomcx/srvwbuf/Main.lean`, translate `examples/axiomcx/srvwbuf` with a
project of `etc/goose.py` like `grpcdriver`'s, and build the module. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.axiomcx.srvwbuf
public import Proof.google_golang_org.grpc.InvGrpcRun
public import Proof.google_golang_org.grpc.MaxSendMsgSize
public import Proof.google_golang_org.grpc.NewServer
public import Proof.google_golang_org.grpc.chainUnaryInterceptors
public import Proof.google_golang_org.grpc.chainStreamInterceptors
public import Proof.google_golang_org.grpc.chainUnaryServerInterceptors
public import Proof.google_golang_org.grpc.chainStreamServerInterceptors
public import Proof.google_golang_org.grpc.internal.stats.NewCombinedHandler
public import Proof.google_golang_org.grpc.internal.grpcsync.NewEvent
public import Proof.google_golang_org.grpc.Server__Serve
public import Proof.net.Listen
public import Net.Proof.net.Listen
public import Net.Proof.net.Dial
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section
set_option linter.all false
noncomputable section
namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdGrove Net
namespace github_com.mit_pdos.etcd_grove.examples.axiomcx.srvwbuf

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The real `WriteBufferSize(n)`, any `n`, is a neutral option. -/
abbrev WriteBufferSize.spec : Prop :=
  ∀ (n : w64),
  {{ (True : IProp GF) }}
    (App (Val (@! google_golang_org.grpc.WriteBufferSize)) (Val #n))
  {{ (v : GoInterface), RET #v; grpcSrvOpt v .neutral }}

set_option goose.wp.extras true in
theorem WriteBufferSize.wp_proof : WriteBufferSize.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist s
  wp_func_lits
  wp_func_call
  wp_call
  wp_auto
  ipersist «$r0»
  imodintro
  iapply HΦ
  unfold grpcSrvOpt srvOptFnOk
  iexists _, _
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact «$r0»
  imodintro
  iintro %p %so %Ψ Hp HΨ
  wp_auto
  iapply HΨ $$ Hp
  ipureintro
  exact ⟨(by unfold srvOptsSameBut; rfl), (by unfold srvCodecOk; exact Or.inl rfl), rfl, rfl, rfl⟩

/-- **The counterexample**: `Main` does not panic. -/
theorem Main.wp_noPanic
    (wp_Listen : EtcdGrove.net.Listen.spec (GF := GF) (hG := hG))
    (wp_Dial : ∀ [HasExt netExt], _root_.Perennial.net.Dial.spec (GF := GF) (hG := hG))
    (wp_NewServer : grpc.NewServer.spec (GF := GF) (hG := hG))
    (wp_Serve : grpc.Server.Serve.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 30)] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
       isPkgInit (PROP := IProp GF) pkg_id.net ∗ netAddrFree (GF := GF) go!"127.0.0.1:7391" }}
      (App (Val (@! Main)) (Val #()))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hgrpc, #Hnet, Hfree⟩ HΦ
  rw [FuncUnfold.func_unfold (f := Main)]
  wp_auto
  wp_apply wp_Listen go!"tcp" go!"127.0.0.1:7391" $$ [Hfree] as %l %err Hl
  · iframe Hfree
    ipureintro; rfl
  icases Hl with (⟨%He, Hla, Hleft⟩ | %He)
  rotate_left
  · cases err with
    | nil => exact absurd rfl He
    | ok e =>
      try wp_auto
      iapply HΦ
      itrivial
  subst He
  try wp_auto
  wp_apply WriteBufferSize.wp_proof as %o #Ho
  try wp_auto
  wp_apply wp_slice_literal (V := GoInterface) [o]
  isplitr
  · ipureintro; rfl
  iintro %osl ⟨Hosl, -⟩
  imod ownSlice_persist _ _ _ $$ Hosl with #Hosl
  try wp_auto
  wp_apply (wp_NewServer _ [o] [.neutral]) $$ [] as %gs Hgs
  · iframe #
    iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).mpr; iempintro
  simp only [show srvOptsUnary [SrvOptKind.neutral] = [] from rfl, show srvOptsStream [SrvOptKind.neutral] = [] from rfl]
  -- the address's table: empty
  iunfold netAddrLeft at Hleft
  icases Hleft with ⟨%hX, Hp, #Hv, #Hti⟩
  iapply fupd_wp
  imod netProto_alloc (Gg := hG.goose_globalGS) ⊤ with ⟨%π, #Hreg⟩
  imod depSlots_alloc (Gg := hG.goose_globalGS) ⊤ with ⟨%σ, #Hslots⟩
  imod grpc_addr_set_tok (Gg := hG.goose_globalGS) (π := π) (σ := σ) ⊤ go!"127.0.0.1:7391"
    (fun _ => none) $$ Hreg Hslots Hp Hv Hti with #Ha
  imodintro
  try wp_auto
  wp_apply wp_fork $$ []
  · try wp_auto
    ihave ⟨%P, %P', #Hap⟩ := grpcAddrAt_proto (Gg := hG.goose_globalGS) (π := π) (σ := σ) _ _ $$ Ha
    wp_apply wp_Dial go!"tcp" _root_.Perennial.net.tcpNet_tcp go!"127.0.0.1:7391" iprop(True)
      (fun _ => iprop(True)) $$ [] as %c %e -
    · isplitr
      · ipureintro; decide
      isplit
      · itrivial
      imod dial_au (Gg := hG.goose_globalGS) $$ Hap with ⟨%S, HS, Hk⟩
      imodintro
      iexists S
      iframe HS
      iintro %cn %hcn H1 H2 H3
      ispecialize Hk $$ %cn %hcn H1 H2 H3
      isplit
      · icases Hk with ⟨Hk, -⟩
        iintro H
        imod Hk $$ H with -
        imodintro; itrivial
      · icases Hk with ⟨-, Hk⟩
        iexact Hk
    try wp_auto
    first | itrivial | (ipureintro; rfl)
  try wp_auto
  iunfold netListenerAt at Hla
  icases Hla with ⟨-, Hla⟩
  wp_apply (wp_Serve gs l go!"127.0.0.1:7391" (fun _ => none)) $$ [Hgs Hla] as %err2 -
  · iapply grpcServeTok_at
    unfold grpcServeTokAt
    iexists ⟨[], [], [], []⟩, []
    isplitl [Hgs]
    · iexact Hgs
    isplitl [Hla]
    · iexact Hla
    isplitr
    · ipureintro; simp [grpcSrvNodup]
    isplitr
    · iright
      unfold grpcRepliesBounded
      iintro !> %n %ent %h
      cases h
    isplitr
    · iexists hX, π, σ
      iexact Ha
    unfold grpcServes
    iintro !> %n %ent %h
    cases h
  try wp_auto
  iapply HΦ
  itrivial

/-- From the axioms, nothing assumed but the packages' initialization, the free address and the thread bound. -/
theorem Main.wp_noPanic_closed [ThreadBoundLe GF (2 ^ 30)] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
       isPkgInit (PROP := IProp GF) pkg_id.net ∗ netAddrFree (GF := GF) go!"127.0.0.1:7391" }}
      (App (Val (@! Main)) (Val #()))
    {{ RET #(); True }} :=
  Main.wp_noPanic (EtcdGrove.net.Listen.wp_proof _root_.Perennial.net.Listen.wp_proof)
    _root_.Perennial.net.Dial.wp_proof
    (grpc.NewServer.wp_proof istats.NewCombinedHandler.wp_proof grpcsync.NewEvent.wp_proof
      (grpc.chainUnaryServerInterceptors.wp_proof grpc.chainUnaryInterceptors.wp_proof)
      (grpc.chainStreamServerInterceptors.wp_proof grpc.chainStreamInterceptors.wp_proof))
    grpc.Server.Serve.wp_proof

#print axioms WriteBufferSize.wp_proof
#print axioms Main.wp_noPanic
#print axioms Main.wp_noPanic_closed

end proof

end github_com.mit_pdos.etcd_grove.examples.axiomcx.srvwbuf
end Perennial
