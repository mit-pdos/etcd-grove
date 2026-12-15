/-
**The server's lock `s.mu` once it serves** (#81 group S, stage B7: the design `s6/S32-DESIGN.md` of
the grpc track, "The server's lock"). Internal to grpc (not in `etc/api/grpc.txt`); definitions and
lemmas only, no axiom.

`NewServer` makes `s.mu` a mutex whose lock invariant is `True` (`grpcSrvNew`: the fields are the
predicate's, exclusive). Once it serves, the fields `s.mu` guards are shared between `Serve`, the
connections' goroutines (`handleRawConn`'s `addConn`, `serveStreams`'s `removeConn`) and, later,
`Stop`: an **overlay** on the `True` lock, `inv (ownMutex γm mu ∨ srvMuW gs L)` (`srvMuOverlay`, `γm`
the mutex's ghost name). A holder of the lock (`Lock`'s `ownMutex`, exclusive: `ownMutex_exclusive`) swaps it for the fields
(`srvMu_take`) and swaps them back before `Unlock` (`srvMu_give`), as the client's `cc.mu`
(`cliConnMu_take`/`cliConnMu_give`, `InvGrpcCliConn.lean`).

The fields (`srvMuW gs L`):
* `conns`: `nil` (stopped) or a map from a listener's address to a non-nil map of the served
  connections accepted on it, each one's `srvTransIs` (`srvConnOk`: what `Stop`/`GracefulStop`
  need to `Close`/`Drain` it);
* `drain`;
* `L`: the rest, `Serve`'s (`lis`, `serve`, `events`; the listener's ownership, decision E), a
  parameter here so that `addConn`/`removeConn` hold whatever `Serve` keeps there.
And, read-only (frozen by `Serve`), the condition variable `cv` on `s.mu` (`removeConn`'s
`Broadcast`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer
public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]

/-- **`st` is a served connection** (persistent): some `srvTransIs` of it. -/
def srvConnOk (st : Loc) : IProp GF :=
  iprop(∃ (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames),
    srvTransIs st Svc Ps sc γ)

instance srvConnOk_persistent (st : Loc) : Persistent (srvConnOk (GF := GF) st) := by
  unfold srvConnOk; infer_instance

/-- **The connections' map `cm`** (`s.conns`): `nil`, or a map from a listener's address to a map
of served connections (`map[*serverTransport]bool`), both owned. -/
def srvConnsOk (cm : Loc) : IProp GF :=
  iprop(⌜cm = null⌝ ∨ ∃ Mc : GMap GoString Loc, ownMap cm (DFrac.own 1) Mc ∗
    [∗map] _a ↦ m ∈ Mc, ∃ M : GMap Loc Bool, ownMap m (DFrac.own 1) M ∗
      [∗map] st ↦ _b ∈ M, srvConnOk st)

/-- **The fields `s.mu` guards** (see the module docstring). -/
def srvMuW (gs : Loc) (L : IProp GF) : IProp GF :=
  iprop(∃ (cm : Loc) (dr : Bool),
    structFieldRef google_golang_org.grpc.Server go!"conns" gs ↦ cm ∗ srvConnsOk cm ∗
    structFieldRef google_golang_org.grpc.Server go!"drain" gs ↦ dr ∗ L)

/-- The namespace of `s.mu`'s overlay. -/
def grpcSrvMuN : Namespace := nroot .@ "grpcSrvMu"

/-- **`s.mu` of a serving server** (persistent; see the module docstring): the mutex of
`grpcSrvNew` (lock invariant `True`), the overlay exchanging its lock for the fields, and the
condition variable `cv`, read-only. -/
def srvMuOverlay (gs : Loc) (L : IProp GF) : IProp GF :=
  iprop(∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs)
      (BI.pure True : IProp GF) ∗
    inv grpcSrvMuN iprop(sync.ownMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs) ∨
      srvMuW gs L) ∗
    ∃ cv : Loc, structFieldRef google_golang_org.grpc.Server go!"cv" gs ↦□ cv ∗
      sync.isCond cv (interface.mk (go.GoType.PointerType _root_.Perennial.sync.Mutex.ty)
        #(structFieldRef google_golang_org.grpc.Server go!"mu" gs)))

instance srvMuOverlay_persistent (gs : Loc) (L : IProp GF) :
    Persistent (srvMuOverlay (GF := GF) gs L) := by
  unfold srvMuOverlay; infer_instance

/-- **`s.mu`'s holder exchanges its lock for the fields.** -/
theorem srvMu_take [sync.Assumptions] (γm : internal.sync.LockNames) (gs : Loc) (L : IProp GF) :
    ⊢ inv grpcSrvMuN iprop(sync.ownMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs) ∨
        srvMuW (GF := GF) gs L) -∗
      sync.ownMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs) ={⊤}=∗
        ▷ srvMuW gs L := by
  iintro #Hinv Hm
  imod inv_acc (E := ⊤) (show ↑grpcSrvMuN ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hm2 | Hw)
  · iexfalso
    iapply sync.ownMutex_exclusive γm _ $$ Hm Hm2
  imod Hclose $$ [Hm] with -
  · inext; ileft; iexact Hm
  imodintro
  iexact Hw

/-- **`s.mu`'s holder gives the fields back for its lock.** -/
theorem srvMu_give [sync.Assumptions] (γm : internal.sync.LockNames) (gs : Loc) (L : IProp GF) :
    ⊢ inv grpcSrvMuN iprop(sync.ownMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs) ∨
        srvMuW (GF := GF) gs L) -∗
      ▷ srvMuW gs L ={⊤}=∗
        sync.ownMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs) := by
  iintro #Hinv Hw
  imod inv_acc (E := ⊤) (show ↑grpcSrvMuN ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hm | Hw2)
  · imod Hclose $$ [Hw] with -
    · inext; iright; iexact Hw
    imodintro
    iexact Hm
  · iunfold srvMuW at Hw Hw2
    icases Hw with ⟨%cm1, %dr1, >Hc1, -⟩
    icases Hw2 with ⟨%cm2, %dr2, >Hc2, -⟩
    iexfalso
    iapply cl_loc_pointsto_excl $$ [Hc1 Hc2]
    iframe

end defs

end EtcdGrove
end Perennial
