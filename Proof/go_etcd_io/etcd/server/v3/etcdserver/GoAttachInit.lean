/-
**`GoAttach`'s protocol, set up** (`InvGoAttach.lean`; what `start` does; until 2026-12-27 in `InvStart.lean`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`s.stopping` before `start`** (#102 item 6, 2026-12-27: `NewServer` makes the channel, so that the server's
goroutines may be told of its stop before it is started): a channel nothing has closed, whose close is `run`'s. -/
def srvStoppingBuilt (s : Loc) : IProp GF :=
  iprop(∃ (ch : Loc) (γch : ChanNames), ⌜ch ≠ null⌝ ∗ srvStoppingAddr' s ↦ ch ∗
    ownStopChan ch γch iprop(True) .Pending)

/-- Copies of `P` as copies of `Q`, given a persistent `R` with which `P` gives `Q`. -/
theorem replicate_map (P Q R : IProp GF) [Persistent R] (M : Nat) (h : R ∗ P ⊢ Q) :
    R ∗ ([∗list] _x ∈ List.replicate M (), P) ⊢ [∗list] _x ∈ List.replicate M (), Q := by
  iintro ⟨#HR, Hs⟩
  iapply BigSepL.bigSepL_impl $$ Hs
  iintro !> %k %x %_ HP
  iapply h
  iframe HR HP

/-- **`GoAttach`'s protocol, set up** (`start`): from the `stopping` channel's closer view, the
zero `wg` and `wgMu`, and the fields the protocol reads, the protocol (`srvGoAttachOk`), the
closer's token (`run`'s shutdown's), the stop's hold (`goHold`: the stop right's holder's) and the reader slots of
`wgMu`. -/
theorem goAttach_init (s ch : Loc) (γch : ChanNames) (c : GoInterface) (l : Loc)
    (hbound : 3 * threadBound GF ≤ 2 ^ 31) :
    ⊢ srvStoppingAddr' s ↦□ ch -∗ ownStopChan ch γch iprop(True) .Pending -∗
      srvWgAddr s ↦ (zero_val sync.WaitGroup) -∗ srvWgMuAddr s ↦ (zero_val sync.RWMutex) -∗
      srvCtxAddr s ↦□ c -∗ srvLgAddr s ↦□ l -∗ zapLoggerOk l -∗ raftPool (srvLgReader s) ={⊤}=∗
      ∃ γ : GoNames, srvGoAttachOk s γ ∗ token γ.close ∗ goHold γ ∗
        [∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (),
          srvWgReaderAt s γ := by
  iintro #Hchf Hch Hwg HwgMu #Hctx #Hlg #Hlz #HrP
  unfold ownStopChan
  icases Hch with ⟨%γchi, #Hint, Hflag⟩
  imod sync.init_WaitGroup goAttachWGN (srvWgAddr s) $$ Hwg with ⟨%γwg, #Hiswg, Hctr, Hwait⟩
  imod ghostVar_alloc true with ⟨%γb, Hb⟩
  icases ghostVar_halves γb true $$ Hb with ⟨Hb1, Hb2⟩
  imod token_alloc with ⟨%γclose, Hclose⟩
  imod token_alloc with ⟨%γwt, Hwt⟩
  imod ownTokAuth_alloc with ⟨%γrun, Hrun⟩
  imod ownTokAuth_alloc with ⟨%γpend, Hpend⟩
  imod ownTokAuth_alloc with ⟨%γatt, Hatt⟩
  imod (dghostVar_alloc (GF := GF) false) with ⟨%γhold, Hhold⟩
  ihave H0 := levelToks_zero (GF := GF) 0
  ihave H1 := levelToks_zero (GF := GF) 1
  ihave H5 := levelToks_zero (GF := GF) 5
  let γ : GoNames := ⟨γb, γclose, γwg, γrun, γch, γchi, γwt, γpend, γatt, γhold⟩
  icases ((dghostVar_fractional (GF := GF) γchi.doneGn false).fractional (1 : Qp).half.half (1 : Qp).half.half).1
    $$ [Hflag] with ⟨Hflag, Hflag2⟩
  · rw [Qp.half_add_half]; iexact Hflag
  imod inv_alloc goAttachN ⊤ (goAttachInv γ) $$ [Hb2 Hctr Hrun Hpend Hatt H0 H1 H5 Hwait Hwt Hflag2] with #Hinv
  · inext
    iunfold goAttachInv
    iexists true, (W32 0), 0, 0, 0, DFrac.own 1
    iframe Hb2 Hctr Hrun Hpend Hatt H0 H1 H5
    isplitr
    · ipureintro; constructor <;> simp
    isplitr
    · ipureintro; exact Or.inl rfl
    iright
    iframe Hwait Hwt Hflag2
    ipureintro; rfl
  imod sync.init_RWMutex (wgMuP γ) (srvWgMuAddr s) $$ [Hb1 Hflag] HwgMu with Hslots
  · inext
    iunfold wgMuP
    iexists true
    iframe Hb1
    iunfold stopPart
    simp only [↓reduceIte]
    iexact Hflag
  icases sync.ownRWMutex_slots_guard _ _ $$ Hslots with ⟨Hslots, #Hguard⟩
  ihave #Hok : srvGoAttachOk s γ $$ []
  · iunfold srvGoAttachOk
    iexists ch, c
    iframe #
    ipureintro; exact hbound
  imodintro
  iexists γ
  iframe Hok Hclose
  isplitl [Hhold]
  · iunfold goHold; iexact Hhold
  iapply replicate_map _ _ (srvGoAttachOk s γ) $$ [$Hok $Hslots]
  iintro ⟨#Hok', Hslot⟩
  iunfold srvWgReaderAt
  iframe Hok' Hslot

end lemmas

end EtcdGrove
end Perennial
