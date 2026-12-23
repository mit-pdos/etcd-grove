/- Lean-first (no Rocq counterpart).

# A receiver's share of `s.readych` (etcd-dist N5, `notes/etcd-dist-plan.md` §19)

`srvReadyRecv s` (persistent): `s.readych`'s field, read-only, and the broadcast idiom's persistent part of the
channel (`ownBroadcastChan … .Unknown`, nothing promised to receivers: `True`), what `ReadyNotify()`'s caller
receives on. `srvReadyCh_recv` splits it off the right to close the channel (`srvReadyCh`, `InvMonitors.lean`),
which stays whole for `publishV3`. `srvReadyRecvAt s P` is the share that gives `P` at a receive, and
`srvReadyBoot s ρ` one that gives that the server applied the cluster's bootstrap log.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvMonitors
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart
public import Perennial.Ghost.Token

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A receiver's share of `s.readych`** (persistent; see the file header). -/
def srvReadyRecv (s : Loc) : IProp GF :=
  iprop(∃ (rdc : GoChan) (γ : ChanNames), structFieldRef EtcdServer go!"readych" s ↦□ rdc ∗
    ownBroadcastChan rdc γ iprop(True) .Unknown)

instance srvReadyRecv_persistent (s : Loc) : Persistent (srvReadyRecv (GF := GF) s) := by
  unfold srvReadyRecv; infer_instance

/-- **The receiver's share, split off the right to close `s.readych`** (which stays whole). -/
theorem srvReadyCh_recv (s : Loc) : srvReadyCh (GF := GF) s ⊢ srvReadyCh s ∗ srvReadyRecv s := by
  iintro H
  iunfold srvReadyCh at H
  icases H with ⟨%rdc, %γ, #Hf, Hc⟩
  icases ownBroadcastChan_open _ _ _ _ $$ Hc with ⟨%γch, #Hint, Hown⟩
  isplitl [Hown]
  · iunfold srvReadyCh
    iexists rdc, γ
    iframe Hf
    iapply ownBroadcastChan_close _ _ _ .Pending γch
    iframe Hint Hown
  · iunfold srvReadyRecv
    iexists rdc, γ
    iframe Hf
    iapply ownBroadcastChan_close _ _ _ .Unknown γch
    iframe Hint

/-! ## The receiver's share with what the publisher leaves (moved from `ReadyPublished.lean`, #102 item 6, 2026-12-22) -/

/-- **A receiver's share of `s.readych` that gives `P`** (persistent): once the channel is closed, a receive gives `P`,
which the publisher deposited before it closed the channel (`srvReadyCh_after`). -/
def srvReadyRecvAt (s : Loc) (P : IProp GF) : IProp GF :=
  iprop(∃ (rdc : GoChan) (γ : ChanNames), structFieldRef EtcdServer go!"readych" s ↦□ rdc ∗
    ownBroadcastChan rdc γ iprop(|={⊤}=> P) .Unknown)

instance srvReadyRecvAt_persistent (s : Loc) (P : IProp GF) :
    Persistent (srvReadyRecvAt s P) := by
  unfold srvReadyRecvAt; infer_instance

/-- Retell the broadcast invariant with the update granted by its done flag. -/
private theorem ready_done (sc : GoChan) (γs : ChanNames) (γi : BroadcastInternalNames)
    (P : IProp GF) :
    isBroadcastChanInternal sc γs γi iprop(True) ∗
      (□ (dghostVar γi.doneGn .discard true ={⊤}=∗ P)) ⊢
        isBroadcastChanInternal sc γs γi iprop(|={⊤}=> P) := by
  unfold isBroadcastChanInternal
  iintro ⟨⟨#Hch, #Hinv⟩, #Hdone⟩
  isplitr
  · iexact Hch
  iapply inv_alter $$ Hinv
  inext
  imodintro
  iintro Hb
  unfold broadcastInv
  icases Hb with ⟨%st, Hc, Hs⟩
  isplitl [Hc Hs]
  · iexists st
    iframe Hc
    rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    all_goals first
      | iexact Hs
      | (icases Hs with ⟨-, #Hd⟩
         isplitl []
         · imodintro; iapply Hdone $$ Hd
         · iexact Hd)
  · iintro Hb
    icases Hb with ⟨%st, Hc, Hs⟩
    iexists st
    iframe Hc
    rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    all_goals first
      | iexact Hs
      | (icases Hs with ⟨-, #Hd⟩
         isplitl []
         · imodintro; itrivial
         · iexact Hd)

/-- Hold the broadcast close right until the publisher deposits its result. -/
theorem srvReadyCh_after (s : Loc) (P : IProp GF) [Persistent P] [Timeless P] :
    srvReadyCh (GF := GF) s ⊢ |={⊤}=> (P ={⊤}=∗ srvReadyCh s) ∗ srvReadyRecvAt s P := by
  iintro H
  iunfold srvReadyCh at H
  icases H with ⟨%rdc, %γ, #Hf, Hc⟩
  icases ownBroadcastChan_open _ _ _ _ $$ Hc with ⟨%γch, #Hint, Hown⟩
  imod token_alloc (GF := GF) with ⟨%k, Hk⟩
  imod inv_alloc nroot ⊤ iprop(dghostVar γch.doneGn (.own (1 : Qp).half) false ∨ token k ∗ P)
      $$ [Hown] with #Hinv
  · inext; ileft; iexact Hown
  imodintro
  isplitl [Hk]
  · iintro #HP
    iinv Hinv with Hi Hclose
    icases Hi with (>Hown | ⟨>Hk', -⟩)
    · imod Hclose $$ [Hk] with -
      · inext; iright; iframe Hk HP
      imodintro
      iunfold srvReadyCh
      iexists rdc, γ
      iframe Hf
      iapply ownBroadcastChan_close _ _ _ .Pending γch
      iframe Hint Hown
    · iexfalso; iapply token_exclusive $$ Hk Hk'
  iunfold srvReadyRecvAt
  iexists rdc, γ
  iframe Hf
  iapply ownBroadcastChan_close _ _ _ .Unknown γch
  isplitr
  · iapply ready_done
    isplitr
    · iexact Hint
    iintro !> #Hd
    iinv Hinv with Hi Hclose
    icases Hi with (>Hown | ⟨Hk', >#HP⟩)
    · ihave %h := dghostVar_agree _ _ _ _ _ $$ Hown Hd
      contradiction
    imod Hclose $$ [Hk'] with -
    · iright; iframe Hk'; inext; iexact HP
    imodintro
    iexact HP
  itrivial

instance srvBootApplied_timeless (ρ : ReqNames) : Timeless (srvBootApplied (GF := GF) ρ) := by
  unfold srvBootApplied appliedAtLeast; infer_instance

/-- **A receiver's share of `s.readych` that gives the boot evidence** (persistent; #102 item 6, 2026-12-22): once the
channel is closed, a receive gives something, `P`, from which the server applied the cluster's bootstrap log
(`srvBootApplied`). `P` is the publisher's: the evidence itself (`Start.spec`), or more (the crash start's
`readyPublished`). -/
def srvReadyBoot (s : Loc) (ρ : ReqNames) : IProp GF :=
  iprop(∃ P : IProp GF, srvReadyRecvAt s P ∗ □ (P -∗ srvBootApplied ρ))

instance srvReadyBoot_persistent (s : Loc) (ρ : ReqNames) : Persistent (srvReadyBoot (GF := GF) s ρ) := by
  unfold srvReadyBoot; infer_instance

theorem srvReadyBoot_intro (s : Loc) (ρ : ReqNames) (P : IProp GF) (h : P ⊢ srvBootApplied ρ) :
    srvReadyRecvAt s P ⊢ srvReadyBoot s ρ := by
  iintro #H
  iunfold srvReadyBoot
  iexists P
  iframe H
  iintro !> HP
  iapply h $$ HP

/-- **`publishV3`'s resources** (2026-10-23; prove-ps2-srvgoroutines, 2026-11-24, with its body): the right
to close `s.readych` (`srvReadyCh`), (#102 item 6, 2026-12-22) given up only for the evidence that the server applied
the cluster's bootstrap log, the server's attributes (`srvAttrsRO`), and the reader slots its
proposals take (`raftRequest`'s, given back by each: one of `leadTimeMu` with one of the transport,
`srvLeadTimeReader`, and the auth store's reader resource `E.RD`), which `NewServer` carves from the
stocks it leaves after the revocation's pool. -/
def srvPublishRes (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) : IProp GF :=
  iprop((srvBootApplied ρ ={⊤}=∗ srvReadyCh s) ∗ srvAttrsRO s ∗ srvLeadTimeReader s ∗ E.RD)

end defs

end EtcdGrove
end Perennial

end
