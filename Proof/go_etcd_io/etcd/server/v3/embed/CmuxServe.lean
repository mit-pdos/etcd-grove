/-
A gRPC server and an HTTP/1 server on one port, through cmux: what `serve` (`server/embed/serve.go`) needs of the two listeners it makes of a
client listener, `m.Match(cmux.HTTP2())` (or `cmux.Any()`) and `m.Match(cmux.HTTP1())`, when the port speaks grpc's protocols. (real start-up
P11, 2026-12-25; lean-first, no Rocq counterpart)
-/
module

public import Proof.github_com.soheilhy.cmux.Defs
public import Proof.github_com.soheilhy.cmux.PrefaceDefs
public import Proof.google_golang_org.grpc.InvGrpcRun

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [hX : HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [cmux_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- **What grpc's clients send is a client preface, or the start of one**: the statement of the axiom `grpcCliPI_first` (`InvGrpcDialOk.lean`),
a hypothesis of `embed.serveCtx.serve`'s proof until that axiom is linked. (`cmux.preface` is the same bytes as `clientPrefaceBytes`.) -/
abbrev embed.grpcPreface.law (Svc : GrpcSvc GF) : Prop :=
  ∀ (cn : Nat) (W : List w8), grpcCliPI Svc cn W ⊢ ⌜W <+: clientPrefaceBytes ∨ clientPrefaceBytes <+: W⌝

/-- The premise `cmux.sentOk` of a `Match` whose matchers are only right about such bytes (`cmux.HTTP1.spec`). -/
theorem embed.sentOk_grpc (la : GoString) (Svc : GrpcSvc GF) (law : embed.grpcPreface.law Svc) :
    ⊢ cmux.sentOk la (fun _ => grpcCliPI Svc) cmux.prefaceOk := by
  unfold cmux.sentOk
  iintro !> %a %cn %R - H
  iunfold protoPrefix at H
  icases H with (%h | ⟨%ext, %h, H⟩)
  · ipureintro; subst h; exact Or.inl List.nil_prefix
  · ihave %h2 := law cn ext $$ H
    ipureintro
    rcases h2 with h2 | h2
    · exact Or.inl (h.trans h2)
    · exact List.prefix_or_prefix_of_prefix h h2

/-- **The right to serve a grpc server on a listener of cmux's**, whatever its matcher (`M`): a connection the mux hands on is one the port
accepted. Nothing is asked of the clients. -/
theorem embed.grpcServeTok_mux (gs : Loc) (l' : GoInterface) (la : GoString) (M : List w8 → Prop) (Svc : GrpcSvc GF)
    (ics sics : List GoFunc) (svcs : List GoString) (regs sregs : List (GoString × GoFunc × GoInterface)) [σ : NetSlotGS]
    (hn : ((regs ++ sregs).map Prod.fst).Nodup) :
    lisServe l' (cmux.muxAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc) M) ∗
      grpcSrvNew gs ics sics svcs regs sregs ∗ ⌜grpcRepliesFit⌝ ∗
      grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc ∗ grpcServes Svc ics sics regs sregs
    ⊢ grpcServeTok gs l' la Svc := by
  iintro ⟨Hl, Hn, Hf, Ha, Hs⟩
  iapply grpcServeTok_lis
  unfold grpcServeTokLis
  iexists ⟨ics, sics, regs, sregs⟩, svcs, false
  iframe Hn Hs
  isplitr
  · ipureintro; exact hn
  iexists hX, π, σ
  isplitl [Hl]
  · iapply lisServe_mono $$ [$Hl]
    iintro !> %x Hx !>
    iapply cmux.muxAccepted_netAccepted $$ Hx
  · ileft
    isplitl [Hf]
    · icases Hf with %hf; ipureintro; exact Or.inl hf
    iexact Ha

/-- **The listener of `Match(cmux.HTTP1())` on such a port delivers no connection** (`cmux.HTTP1.spec`: no client preface matches), so it
meets any contract, `fun _ => False` included. -/
theorem embed.lisServe_noMatch (l' : GoInterface) (la : GoString) (P Q : GoString → Net.Proto GF) (C : GoInterface → IProp GF) :
    lisServe l' (cmux.muxAccepted la P Q (fun _ => False)) ⊢ lisServe l' C := by
  iintro Hl
  iapply lisServe_mono $$ [$Hl]
  iintro !> %x Hx
  iunfold cmux.muxAccepted at Hx
  icases Hx with ⟨%a, %cn, %R, -, -, -, -, %h⟩
  exact h.elim

end

end EtcdGrove
end Perennial
