/- The proof of readiness in the crash startup path. A broadcast channel allocated
by NewServer carries True. Its close right stays in an invariant until publishV3
deposits the successful raft request's result. ReadyNotify can then pass that
result to any receiver, tied to this generation's actual auth store. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ReadyNotify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__publishV3
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PublishFloor
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Perennial.Ghost.Token

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A committed request and its auth publication in this server's store. -/
def readyPublished (E : apply.AEnv GF) (ρ : ReqNames) (H : List EntryModel := []) : IProp GF :=
  iprop(∃ (rq : apply.IRRModel) (L : List EntryModel),
    srvRLogLb ρ.raft L ∗ pubAfterM ρ.kv.au E ρ rq L ∗ srvReqLogLb ρ.raft H ∗ ⌜publishFloor H L⌝)

instance readyPublished_persistent (E : apply.AEnv GF) (ρ : ReqNames) (H : List EntryModel) :
    Persistent (readyPublished E ρ H) := by
  unfold readyPublished; infer_instance

instance readyPublished_timeless (E : apply.AEnv GF) (ρ : ReqNames) (H : List EntryModel) :
    Timeless (readyPublished E ρ H) := by
  unfold readyPublished pubAfterM srvReqLogLb
  cases ρ.kv.au <;> infer_instance

/-- After the member announces readiness, the auth store has published a state
at a requested log extending the supplied floor. -/
theorem readyPublished_auth (E : apply.AEnv GF) (ρ : ReqNames) (H : List EntryModel)
    (hau : ρ.kv.au = true) (hc : uint.Z ρ.kv.c0 ≤ uint.Z ρ.raft.ai0) :
    srvRaftLogInv ρ.raft ∗ readyPublished E ρ H ⊢ |={⊤}=>
      ∃ L', ⌜H <+: L'⌝ ∗ srvReqLogLb ρ.raft L' ∗ authPubAt E.authMode (kvAuth ρ.kv L') := by
  unfold readyPublished
  rw [hau]
  iintro ⟨#Hrl, %rq, %L, -, #Hpub, #Hhigh, %h⟩
  iunfold pubAfterM at Hpub
  icases Hpub with ⟨%e, #HL, %he, #Hafter⟩
  imod srvReqLogLb_of_rlogLb ρ.raft ⊤ (fun _ _ => CoPset.mem_full) (L ++ [e]) $$ Hrl HL
    with ⟨%L', #HL', %heq⟩
  iunfold srvReqLogLb at Hhigh HL'
  iunfold srvReqLogLb
  ihave %hcomp := mono_list_lb_valid ρ.raft.raft.log H L' $$ Hhigh HL'
  imodintro
  iexists L'
  isplitr
  · ipureintro; exact publishFloor_extend H L L' ρ.raft e h he.2.1 heq hcomp
  iframe HL'
  rw [kvAuth_unmasked, ← kvRaftOfOn_eqv ρ.raft _ _ _ _ _ heq hc]
  iexact Hafter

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

theorem EtcdServer.ReadyNotify.wp_at (s : Loc) (P : IProp GF) :
  {{ srvReadyRecvAt s P }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ReadyNotify")) (Val #()))
  {{ (rdc : GoChan), RET #rdc; ∃ γ : ChanNames, ownBroadcastChan rdc γ iprop(|={⊤}=> P) .Unknown }} := by
  wp_start as Hr
  iunfold srvReadyRecvAt at Hr
  icases Hr with ⟨%rdc, %γ, #Hf, #Hc⟩
  wp_auto
  iapply HΦ
  iexists γ
  iexact Hc

/-- A publisher holds the right to close conditionally on depositing its result. -/
def srvPublishResAfter (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (floor : Bool) : IProp GF :=
  iprop(∃ H : List EntryModel, ⌜floor = false → H = []⌝ ∗ srvReqLogLb ρ.raft H ∗
    (readyPublished E ρ H ={⊤}=∗ srvReadyCh s) ∗ srvAttrsRO s ∗ srvLeadTimeReader s ∗ E.RD)

abbrev EtcdServer.publishV3.specAfter (floor : Bool) : Prop :=
  ∀ (on : Bool) (s : Loc) (d : _root_.Perennial.time.Duration) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ⌜ρ.kv.au = on⌝ ∗
      srvMonitorPermitM on s E ρ ∗ srvPublishResAfter s E ρ floor ∗ raftPool (srvLgReader s) ∗ levelTok 1 ∗
      isServerReadM on s E γr ∗ □ (|==> idCred ρ.ids 1) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"publishV3")) (Val #d))
  {{ RET #(); levelTok 1 }}

end Perennial.EtcdGrove
