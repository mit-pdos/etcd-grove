/-
**One client stream's connection** (#81 group C, step 1: the design `c2/DESIGN.md` of the grpc
track, zeldovich-proving-3): the vocabulary of the specs of the grpc model's `clientTransportStream`
(`models/grpc/model_transport.go`), the client side of `InvGrpcSrvConn.lean`. Internal to grpc (not
in `etc/api/grpc.txt`); definitions only, no axiom.

So far the state under `s.mu`, which every accessor reads:

* `CliSt`: the fields `s.mu` guards that the stream's methods read under it (`state`,
  `headerChanClosed`, `headerValid`, `noHeaders`, `header`, `trailer`, `status`, `bytesReceived`,
  `unprocessed`), as one record. `recvCompress` is not among them: it is read with no lock once the
  header channel is closed (`RecvCompress`), so what holds it is the meaning's (the design's C-F7).
* `cliStateLk s E` (`s.mu`'s lock invariant): those fields at some `σ`, and their meaning `E σ`, the
  stream's (the header and end protocol of the design, §1.2: set by the reader and by whoever wins
  `closeStream`). It is a parameter here, so that the accessors' specs hold of every meaning: each
  takes the caller's update on `E` at the state it reads.

And, for the `ClientConn` methods the transport calls (`addStream`, `removeStream`), `cc.mu`'s
writer's exchange of `sc` for the write side (`cliConnMu_take`, `cliConnMu_give`: the same lemmas as
`ClientConn__exitIdleMode.lean`'s `connMu_take`/`connMu_give`, which a proof module cannot share).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-- **The state `s.mu` guards** (see the module docstring). -/
structure CliSt [GooseExts] where
  state : w32
  hcc : Bool
  hv : Bool
  nh : Bool
  hdr : GoMap
  trl : GoMap
  st : Loc
  br : Bool
  unp : Bool

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`s.mu`'s lock invariant**: the fields at `σ`, and their meaning `E σ`. -/
def cliStateLk (s : Loc) (E : CliSt → IProp GF) : IProp GF :=
  iprop(∃ σ : CliSt,
    structFieldRef google_golang_org.grpc.clientTransportStream go!"state" s ↦ σ.state ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"headerChanClosed" s ↦ σ.hcc ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"headerValid" s ↦ σ.hv ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"noHeaders" s ↦ σ.nh ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"header" s ↦ σ.hdr ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"trailer" s ↦ σ.trl ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"status" s ↦ σ.st ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"bytesReceived" s ↦ σ.br ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"unprocessed" s ↦ σ.unp ∗
    E σ)

/-- **`s.mu`**: the client stream `s`'s state lock, its state meaning `E` (persistent). -/
def cliStateMu (s : Loc) (E : CliSt → IProp GF) : IProp GF :=
  sync.isMutex (structFieldRef google_golang_org.grpc.clientTransportStream go!"mu" s)
    (cliStateLk s E)

instance cliStateMu_persistent (s : Loc) (E : CliSt → IProp GF) :
    Persistent (cliStateMu s E) := by
  unfold cliStateMu; infer_instance

open google_golang_org.grpc (ClientConn) in
/-- Two whole points-tos of one pointer cell exclude each other. -/
theorem cl_loc_pointsto_excl (l : Loc) (v1 v2 : Loc) :
    (l ↦ v1 : IProp GF) ∗ l ↦ v2 ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %He
  subst He
  ihave H := (typedPointsto_frac_add (GF := GF) l v1 1 1).2 $$ [H1 H2]
  · iframe
  ihave H := typedPointsto_split l v1 _ $$ H
  have hh : (typedPointstoDef (GF := GF) l v1 (DFrac.own (1 + 1)) : IProp GF) ⊢
      heapPointsto l (DFrac.own (1 + 1)) #v1 := .rfl
  ihave H := hh $$ H
  ihave %Hv := heapPointsto_frac_valid l (1 + 1) #v1 $$ H
  exfalso
  rw [Qp.val_add] at Hv
  have h1 : (1 : Qp).val = 1 := rfl
  rw [h1] at Hv
  grind

open google_golang_org.grpc (ClientConn) in
/-- `cc.mu`'s writer exchanges the whole of `sc` for the write side (`connMuInv`'s invariant). -/
theorem cliConnMu_take (γ : GrpcConnNames) (conn : Loc) (addrs : List GoString) :
    ⊢ inv (grpcConnMuN γ) iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨
        connMuW (GF := GF) conn γ addrs) -∗
      structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ={⊤}=∗ ▷ connMuW conn γ addrs := by
  iintro #Hinv Hsc
  imod inv_acc (E := ⊤) (show ↑(grpcConnMuN γ) ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hsc2 | Hw)
  · iexfalso
    iapply cl_loc_pointsto_excl $$ [Hsc Hsc2]
    iframe
  imod Hclose $$ [Hsc] with -
  · inext; ileft; iexact Hsc
  imodintro
  iexact Hw

open google_golang_org.grpc (ClientConn) in
/-- `cc.mu`'s writer gives the write side back for the whole of `sc`. -/
theorem cliConnMu_give (γ : GrpcConnNames) (conn : Loc) (addrs : List GoString) :
    ⊢ inv (grpcConnMuN γ) iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨
        connMuW (GF := GF) conn γ addrs) -∗
      ▷ connMuW conn γ addrs ={⊤}=∗ structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null := by
  iintro #Hinv Hw
  imod inv_acc (E := ⊤) (show ↑(grpcConnMuN γ) ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hsc | Hw2)
  · imod Hclose $$ [Hw] with -
    · inext; iright; iexact Hw
    imodintro
    iexact Hsc
  · iunfold connMuW at Hw Hw2
    icases Hw with ⟨%rw1, %i1, %n1, >Hrw1, -⟩
    icases Hw2 with ⟨%rw2, %i2, %n2, >Hrw2, -⟩
    iexfalso
    iapply cl_loc_pointsto_excl $$ [Hrw1 Hrw2]
    iframe

end defs

end EtcdGrove
end Perennial
