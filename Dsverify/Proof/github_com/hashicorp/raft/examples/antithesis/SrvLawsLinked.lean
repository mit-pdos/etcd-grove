/-
Lean-first (no Rocq counterpart).

# #68 H2b: `antSrvLaws.law` from the proved laws and the open ones (helper lw, 2026-11-30)

The hypothesis of tp's composition (`Deploy.lean`'s `antSrvLaws.law`: the laws' prover chooses `LawCh`, and
from the drawn invariants every server's caller laws hold), discharged as far as the laws proved so far allow,
the rest an explicit bundle `antOpenLaws`:

* **the concrete choices** (`antCh`): (helper lcd) the election hooks `antElect` (the role mirror, the pending
  observation, the synced flag, over the packed per-server names `γd`), (helper ha) the reply freeze's hooks (`chan` = `antChan`, `done` = `antDone`, `cellR` = `cellH`, `flightR` = `frH`, the
  tie `tieF`; `req`/`flight` are `True`), the wire `antWa` (helper sr),
  the report state `antRV` (helper tv), `roleMu`'s ghost `antRoleR` over per-server names `γr`/`γo` (helper rp),
  no `fired` evidence, the σ link's mask `gprotN`, and per server the one-shot piece `rcInit` (the role
  invariant's quarter of the role reported, its half of the sync record, its empty deposit map);
* **the allocation at the start** (`antRole_alloc`): those per-server names, and each server's first state from
  its halves of the report protocol (`chInit`, `ant_chInit`);
* **the per-raft-context step** (`srvLaws`' shape, `ServerDefs.lean`): the boot's law gives the node's readiness
  (`Tok.ready`: the boot report mints it, every other law needs it); from it, `rcInit` and the generation's crash
  token, the role invariant `roleSI` of the server's raft context (`roleSI_init`) and the crash token's invariant
  (`antCrN`, which `ant_winView` reads) are allocated, and the other laws hold;
* **proved** at every server: `respLaw` (helper ha: `ant_respLaw`, the reply freeze, `Flight.lean`), `roleLaw` (`ant_roleLaw`), `syncLaw`
  (`ant_syncLaw`), `obsLaw` (`ant_obsLaw`, the role reports' fit by `repFits_role`), `rvLaw`/`pvLaw`/`tnLaw`
  (`ant_rvLaw`, `ant_pvLaw`, `ant_tnLaw`, their fail laws `ant_failLawsV`), raft's image law (`ant_imgLaw`, in
  `ant_srvLaws`), the arm (`ant_srvArm`); (helper hj) `AeFolH` and `AppFolH` (`ant_aeFol`, `ant_appFol`: the follower
  commit's record, `FolRec.lean`);
* **open** (`AntOpenAt`, one field per law, each stated in the form its prover discharges, at the concrete
  choices, per server and raft context, from the deployment's persistent context `antLawCtx`): (helper lcd:
  `LeadAcc` is proved, `ant_leadObs`/`ant_leadSync`; helper tn: `TnSendH` replaced by raft's `TimeoutNow` premises,
  the leader's `led`, as `RvSendH`, `PvSendH` by raft's transport premises, helpers ev, la)
  (helper af: `AeSendH` replaced by raft's `led` in the `AppendEntries` premise, design F) `rxLaws`, `bootLaw` (at the readiness token), and the store laws `stWriteLaw`/`logWriteLaw`/`logDelLaw` (helper rp's
  route: `ant_syncDep`, `roleSI_withdraw`, `antV_write`, over rl's `winRole` per write kind).

`antSrvLaws_of : antOpenLaws → antSrvLaws.law`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Deploy
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerTx
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerPv
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerAe
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerApply
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerBoot
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.TracerStores
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.RxLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.RxRep
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.FolRec

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove EtcdGrove.HraftTrace EtcdGrove.HraftAnt EtcdGrove.HraftCheck EtcdGrove.HraftSim
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet (HK sidOf sidsUpTo sidsUpTo_nodup)

attribute [local instance] GooseGlobalGS.gooseInvGS

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

/-- The deployment's raft hooks without the role mirror and the image hooks (the tracer's network hooks, no
per-request hook): what the leader's facts are stated over. -/
abbrev antNetHooks (N : AntNm) : RaftHooks GF :=
  tracerHooks N.γ (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ _ _ _ => iprop(True))

/-- The report protocol's context of the concrete choices (no `fired` evidence, the link's mask `gprotN`). -/
abbrev antACc (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true) : AntCtx GF :=
  antCtxOf N.γ (hraft_ant.checkCfg D) N.γg N.γa (fun _ _ => iprop(True)) ↑gprotN h

/-- **The per-raft-context step's piece** of server `i` (`LawCh.rcInit`): the role invariant's quarter of the
role reported (at `follower`), its half of the sync record (closed), its deposit map (empty), (helper lcd) its halves
of the role mirror (at `Follower`) and of the pending observation (none), the synced flag (unset); (helper rxa) the tie
of raft's pending-write name, not yet set (`γt`, set by the per-raft-context step to raft's `rc.dur.pw`). -/
def antRcInit0 (γr γo : SID → GName) (γd : SID → RoleD) (i : SID) : IProp GF :=
  iprop(roleQ γr i follower ∗ ghostVar (γo i) (1 : Qp).half ((false, (0 : w32), none, 0) : SyncRec) ∗
    ghostMapAuth (depN (γd i)) 1 (∅ : GMap Nat Nat) ∗ ghostVar (mirN (γd i)) (1 : Qp).half stFollower ∗
    ghostVar (pndN (γd i)) (1 : Qp).half ((none, 0) : PendV) ∗ monoNatAuthOwn (synN (γd i)) 1 0)

/-- The piece with the tie (helper he: FC2, and the commit tie). -/
def antRcInit (γr γo : SID → GName) (γd : SID → RoleD) (γT γC : SID → GName) (γn : AntNames) (i : SID) : IProp GF :=
  iprop(antRcInit0 γr γo γd i ∗ dghostVar (γT i) (DFrac.own 1) (none : Option GName) ∗
    dghostVar (γC i) (DFrac.own 1) (none : Option GName) ∗ epX γn i)

/-- **The concrete `LawCh`**, over the per-server names `γr` (the role reported), `γo` (the sync record),
`γd` (the deposits, the role mirror, the pending observation, the synced flag: `packD`), `γt` (the tie). -/
def antCh (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true) (γr γo : SID → GName) (γd : SID → RoleD)
    :
    LawCh GF where
  elect := antElect N.γ N.γg γd
  req := fun _ _ => iprop(True)
  flight := fun i m => ftH N.γ i (some m)
  done := fun i m γc ok rt => antDone N.γ i m γc ok rt
  wa := antWa N.γ N.γg
  flightR := fun i _ => iprop(frH N.γ i ∗ ∃ f : Option Fact, vfH N.γ i f)
  cellR := fun i o => cellH N.γ i o
  R := antRV (antACc D N h) N.γa γr
  roleR := fun i => antRoleR N.γ N.γg γr (γo i) i
  fired := fun _ _ => iprop(True)
  linkMask := ↑gprotN
  ext := iprop(True)
  rcInit := fun i => iprop(antRcInit γr γo γd N.γ.tie N.γ.tci N.γ i ∗ monoNatAuthOwn (N.γ.tk i) (1 : Qp).half 0)
  wa_ch := antWa_ch N.γ N.γg
  wa_back := antWa_back N.γ N.γg
  chan := fun i m γc => antChan (antACc D N h) γd i m γc
  tie := fun i g => tieX N.γ N.γg γr γo γd i g
  tieC := fun i g => tieCF N.γ i g

/-- The start's choices at the concrete `LawCh`. -/
abbrev antTc (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo : SID → GName) (γd : SID → RoleD) : SrvT GF :=
  antT K D N (antCh D N h γr γo γd) h

/-- **The deployment's persistent context at server `i` and raft context `rc`**, which the open laws are proved
in: the report protocol's invariant, raft's, the node's readiness (`Tok.ready`, minted by its boot), its role
invariant (`roleSI`, helper rp) and raft's crash token's invariant (`antCrN`, helper rw's `ant_winView`), (helper sl)
with raft's crash invariant (`srvDurInvRaw`, which `ant_winView` opens). -/
def antLawCtx (T : SrvT GF) (γr γo : SID → GName) (γd : SID → RoleD) (rc : RCtx GF) (i : SID) : IProp GF :=
  iprop(antInv T.ac ∗ gprot.Inv T.γ ∗ tokF T.ac.γ (.ready (nameOf i)) ∗ inv roleRN (roleSI T.ac.γ T.γ γr (γo i) (γd i) rc i) ∗
    inv antCrN (srvCrashTok rc) ∗ srvDurInvRaw T.γ rc i ∗ tieF T.ac.γ i rc.dur.pw)

instance antLawCtx_persistent T γr γo γd rc i : Persistent (antLawCtx (GF := GF) T γr γo γd rc i) := by
  unfold antLawCtx; infer_instance

variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-- **The open laws at server `k + 1` and raft context `rc`** (one field per law, each in the form its prover
discharges; `T` the concrete choices, `i` the server, `tc` its tracer's context, `ctx` the context `antLawCtx`):
* the reply reports (helper hh, narrowed from he's `rxRep`: the append's and the vote's are proved, `RxRep.lean`'s
  `ant_aeRep`, `ant_rvRep`, the TimeoutNow's `ant_tnRep`; notes §12.6; helper hl: row R7's heartbeat ack is raft's,
  `NetHooks.hb`, §12.6.1; row R9, an append's failure reply whose commit moved, is proved:
  `sim_replyAppendFailMoved_holds`, helper hm; the pre-vote's, `ant_pvRep`, helper hu: §12.6.2; the TimeoutNow reply's
  role, `TnRoleH`, `ant_tnRoleH` from the role invariant's `TnRel`, helper ia: §12.8.f): none open;
* `xfer` (helper hw, narrowed from `stWrite`, notes §12.8.d K9): `XferH`, the view's `xfer` at the report of an election's
  term write started by a leadership transfer (the window lends the TimeoutNow token at `true`), which the client's
  TimeoutNow token gives once it exists (it needs raft's X3, §12.8); the stable store law is proved over it
  (`ant_stWriteLaw`, `ant_stElect`'s third justification); (helper hi) the log store's laws are proved (`ant_logWriteLaw`, `ant_logDelLaw`: the
  follower's append and truncation read the request in flight from the open entry's pin, §12.1.A; the discards and
  the compaction refuted by raft's `noSnap = false`). -/
structure AntOpenAt (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo : SID → GName) (γd : SID → RoleD) (k : Nat) (rc : RCtx GF) : Prop where
  xfer : antLawCtx (antTc K D N h γr γo γd) γr γo γd rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊢
    XferH (antTc K D N h γr γo γd).ac (sidOf (W64 ((k + 1 : Nat) : Int))) rc

instance aeLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (aeLaw (GF := GF) tc wa) := by
  unfold aeLaw; infer_instance
instance rvLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (rvLaw (GF := GF) tc wa) := by
  unfold rvLaw; infer_instance
instance pvLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (pvLaw (GF := GF) tc wa) := by
  unfold pvLaw; infer_instance
instance tnLaw_persistent' (tc : TracerCtx GF) (wa : SID → ChanAnn GF) : Persistent (tnLaw (GF := GF) tc wa) := by
  unfold tnLaw; infer_instance

end defs

/-- **The open laws** (the bundle `antOpenLaws`): at every well-formed deployment `D`, kit names `K` (the run's
protocol `N.γg`, commands of at most 1000 bytes), per-server names, every server `k + 1` and every raft context
`rc` of it with the deployment's hooks, no snapshot and the kit's snapshots' `snapP`, the fields of
`AntOpenAt`. -/
def antOpenLaws : Prop :=
  ∀ {GF : BundledGFunctors} [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
    [GoGlobalContext] [hG : HeapGS HasLC.hasLC GF] [go.Semantics] [NetProtoGS]
    [github_com.hashicorp.raft.Assumptions] [github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
    [ReceiptBoundLe GF (2 ^ 62)]
    (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg) (γr γo : SID → GName) (γd : SID → RoleD)
    (k : Nat) (rc : RCtx GF),
    hraft_ant.wellFormed D → D.kit = K.D → N.γg = K.γs K.D.ns → N.γg.cp = antCp → k < K.D.ns →
    rc.hk = (antTc K D N h.2.2.2 γr γo γd).hk → rc.ownSS = tracer.noSnapsOwn →
    rc.snapP = (antTc K D N h.2.2.2 γr γo γd).snapP →
    AntOpenAt K D N h.2.2.2 γr γo γd k rc

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

/-! ## The allocation -/

/-- One server's role names, fully owned at their first values (the role reported `follower`, the sync
record closed, no deposit; helper lcd: the role mirror at `Follower`, nothing pending, not synced; helper fd: the
tie is `AntNames.tie`, from the draw). -/
def antRoleG3 (a b : GName) (c : RoleD) : IProp GF :=
  iprop(ghostVar a 1 follower ∗ ghostVar b 1 ((false, (0 : w32), none, 0) : SyncRec) ∗
    ghostMapAuth (K := Nat) (V := Nat) (depN c) 1 ∅ ∗ ghostVar (mirN c) 1 stFollower ∗
    ghostVar (pndN c) 1 ((none, 0) : PendV) ∗ monoNatAuthOwn (synN c) 1 0)

/-- The same, of a tuple of names. -/
def antRoleG (n : GName × GName × RoleD) : IProp GF := antRoleG3 n.1 n.2.1 n.2.2

theorem antRole_alloc (vs : List SID) (hnd : vs.Nodup) :
    ⊢ |==> ∃ M : SID → GName × GName × RoleD, [∗list] i ∈ vs, antRoleG (GF := GF) (M i) := by
  induction vs with
  | nil =>
    iexists (fun _ => ((0 : GName), (0 : GName), packD 0 0 0 0))
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hj, hrest⟩ := hnd
    imod ghostVar_alloc (GF := GF) follower with ⟨%a, Ha⟩
    imod ghostVar_alloc (GF := GF) ((false, (0 : w32), none, 0) : SyncRec) with ⟨%b, Hb⟩
    imod ghost_map_alloc_empty (GF := GF) (K := Nat) (V := Nat) with ⟨%c1, Hc1⟩
    imod ghostVar_alloc (GF := GF) stFollower with ⟨%c2, Hc2⟩
    imod ghostVar_alloc (GF := GF) ((none, 0) : PendV) with ⟨%c3, Hc3⟩
    imod mono_nat_own_alloc (GF := GF) 0 with ⟨%c4, Hc4, -⟩
    imod (ih hrest) with ⟨%M, HM⟩
    iexists (fun y => if y = j then (a, b, packD c1 c2 c3 c4) else M y)
    imodintro
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha Hb Hc1 Hc2 Hc3 Hc4]
    · simp only [if_true]; unfold antRoleG antRoleG3
      rw [packD_dep, packD_mir, packD_pnd, packD_syn]; iframe
    · iapply bigSepL_congr_mem rest (fun i => antRoleG (GF := GF) (M i)) _ ?_ $$ HM
      intro i hi
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp only [if_neg this]

/-- **Server `i`'s first tracer state** (`chInit` at the concrete choices), from its role names. -/
theorem ant_chInit (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true) (γr γo : SID → GName) (γd : SID → RoleD)
    (i : SID) :
    antRoleG3 (GF := GF) (γr i) (γo i) (γd i) ⊢ chInit N (antCh D N h γr γo γd) i := by
  unfold antRoleG3 chInit
  iintro ⟨Hr, Ho, Hd, Hm, Hp, Hsy⟩ ⟨Hv, Hs, Ha, Hbt, Happ, Ht, Hcel, Hfr, Htx, Hepx⟩
  unfold trX
  icases Htx with ⟨Hvf, Htc⟩
  ihave ⟨Hvf1, Hvf2⟩ := (ghostVar_split_half (N.γ.vf i) 1 (none : Option Fact)).1 $$ Hvf
  ihave ⟨Hr1, Hr2⟩ := (ghostVar_split_half (γr i) 1 follower).1 $$ Hr
  ihave ⟨Hq1, Hq2⟩ := (ghostVar_split_half (γr i) (1 : Qp).half follower).1 $$ Hr2
  ihave ⟨Ho1, Ho2⟩ := (ghostVar_split_half (γo i) 1 ((false, (0 : w32), none, 0) : SyncRec)).1 $$ Ho
  ihave ⟨Hm1, Hm2⟩ := (ghostVar_split_half (mirN (γd i)) 1 stFollower).1 $$ Hm
  ihave ⟨Hp1, Hp2⟩ := (ghostVar_split_half (pndN (γd i)) 1 ((none, 0) : PendV)).1 $$ Hp
  dsimp only [antCh]
  isplitl [Hv Hs Ha Hr1 Happ Hvf1]
  · unfold antRV
    iexists HraftSim.bootV N.γg.g
    unfold idleTok
    isplitl [Hs Hv]
    · isplitl [Hs]; · iexact Hs
      iexact Hv
    isplitr; · iapply receipt_zero'
    isplitl [Ha]; · iexact Ha
    isplitl [Hr1]; · unfold roleG; rw [show (HraftSim.bootV N.γg.g).role = follower from rfl]; iexact Hr1
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact ⟨Nat.le_refl 1, by show (1 : Nat) < 2 ^ 63; decide⟩
    isplitr
    · rw [viewToks_boot]
      unfold tokSet
      iintro !> %t %ht
      simp at ht
    isplitl [Happ]
    · iapply (show appH (GF := GF) N.γ i 0 ⊢ appH (antACc D N h).γ i (HraftSim.bootV N.γg.g).applied from .rfl)
      iexact Happ
    rw [show (HraftSim.bootV N.γg.g).flight = (none : Option Fact) from rfl]
    unfold vfH; iexact Hvf1
  isplitl [Hq1 Ho1]
  · unfold antRoleR roleQ
    unfold follower at *
    isplitl [Hq1]; · iexact Hq1
    iexists _, _, _; iframe Ho1
    ileft; ipureintro; decide
  isplitl [Hcel Hfr Hvf2]
  · iframe Hfr Hcel
    iexists none; unfold vfH; iexact Hvf2
  isplitl [Hq2 Ho2 Hd Hm1 Hp1 Hsy Hbt Ht Htc Hepx]
  · unfold antRcInit antRcInit0 roleQ
    iframe Hq2 Ho2 Hd Hm1 Hp1 Hsy Hbt Ht Htc Hepx
  isplitl [Hm2]
  · dsimp only [antElect, antRoleS]
    iframe Hm2
    ipureintro; unfold stFollower; word
  dsimp only [antElect, antReadyS]
  iexists 0; iexact Hp2

/-! ## The per-raft-context step -/

/-- **The role invariant at raft's context `rc`** (helper rp's `roleSI`), from the piece `rcInit`. -/
theorem roleSI_init (γ : AntNames) (γg : GNames) (γr γo : SID → GName) (γd : SID → RoleD) (rc : RCtx GF) (i : SID)
    (E : CoPset) :
    antRcInit0 (GF := GF) γr γo γd i ∗ epX γ i ⊢
      |={E}=> inv roleRN (roleSI γ γg γr (γo i) (γd i) rc i) ∗ pvStA γ i none ∗ xfStA γ i false := by
  iintro ⟨H, Hx⟩
  unfold epX
  icases Hx with ⟨Hpv, Hq, Hcl, HR, Hsn, Hxf, Hta, Hfs, Hfo, Hxo⟩
  -- (#68 H2b, helper hx: §12.8.d) the TimeoutNow token: raft's half, the role invariant's half
  ihave ⟨Hxf1, Hxf2⟩ := (ghostVar_split_half (γ.xf i) 1 false).1 $$ Hxf
  imod inv_alloc roleRN E (roleSI γ γg γr (γo i) (γd i) rc i) $$ [H Hq Hcl HR Hsn Hxf2 Hta Hfs Hfo Hxo] with #Hi
  · inext
    unfold antRcInit0
    icases H with ⟨H1, H2, H3, H4, H5, H6⟩
    iapply roleSI_intro
    iframe H1 H2 H3 H4 H5 H6
    isplitl [Hq Hcl HR Hsn Hxf2]
    · iapply pvPart_init
      iframe Hq Hcl HR Hsn Hxf2
    -- (#68 H2b, helper ia: §12.8.f) the TimeoutNow part: nothing answered, no flush in progress
    iapply tnPart_init
    iframe Hta Hfs Hfo Hxo
  imodintro
  iframe Hi
  unfold pvStA xfStA; iframe Hpv Hxf1

theorem antRcInit_open (γr γo : SID → GName) (γd : SID → RoleD) (γT γC : SID → GName) (γn : AntNames) (i : SID) :
    antRcInit (GF := GF) γr γo γd γT γC γn i ⊢
      antRcInit0 γr γo γd i ∗ dghostVar (γT i) (DFrac.own 1) (none : Option GName) ∗
        dghostVar (γC i) (DFrac.own 1) (none : Option GName) ∗ epX γn i := by
  unfold antRcInit
  iintro H
  iexact H

theorem antTc_wa (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo : SID → GName) (γd : SID → RoleD) : (antTc K D N h γr γo γd).wa = antWa N.γ N.γg := rfl

theorem tcOf_rc (T : SrvT GF) (j : w64) (rc : RCtx GF) : (tcOf T j rc).rc = rc := rfl

theorem gprotN_antN : (↑gprotN : CoPset) ⊆ ⊤ \ ↑antN := by
  unfold gprotN antN; solve_ndisj

/-- (helper sl) The store laws' hypotheses at server `k + 1` and raft context `rc` with the deployment's hooks. -/
theorem antSlHyp (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg) (γr γo : SID → GName) (γd : SID → RoleD)
    (k : Nat) (rc : RCtx GF) (hhk : rc.hk = (antTc K D N h.2.2.2 γr γo γd).hk)
    (hik : (antTc K D N h.2.2.2 γr γo γd).ac.ids[k]? = some (sidOf (W64 ((k + 1 : Nat) : Int))))
    (hk64 : k + 1 < 2 ^ 64) (hsz : AntSizes (antTc K D N h.2.2.2 γr γo γd).ac)
    (hpvd : rc.pvd = !(antTc K D N h.2.2.2 γr γo γd).ac.cfg.preVote) :
    SlHyp (antTc K D N h.2.2.2 γr γo γd).ac N.γa γr (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
      (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k (sidOf (W64 ((k + 1 : Nat) : Int))) (fun _ => iprop(True))
      (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) where
  hs := sim_sync
  hL := lkC_linkSync _ N.γa rfl rfl (fun _ hp => hp)
  hE' := gprotN_antN
  hlk := rfl
  hik := hik
  hk := hk64
  hsc := rfl
  hrR := rfl
  hel := elAt_of rc _ N.γ N.γg γd (by rw [hhk]; rfl)
  hfx := h.2.2.2
  hi := rfl
  hγ := rfl
  hsz := hsz
  hvote := by show rc.hk.net.vote = _; rw [hhk]; rfl
  hterm := by show rc.hk.net.term = _; rw [hhk]; rfl
  har := by show rc.hk.img.ar = _; rw [hhk]
  hcl := by show rc.hk.img.cl = _; rw [hhk]
  hresp := by show rc.hk.net.resp = _; rw [hhk]; rfl
  hpvd := hpvd
  hcell := rfl
  hwb := by show rc.hk.img.wb = _; rw [hhk]
  hfl := by show rc.hk.net.flight = _; rw [hhk]; rfl
  hns := by show rc.hk.noSnap = _; rw [hhk]; rfl

/-- **The laws at server `k + 1`** (`antRcLaws` at the concrete choices), from the open ones: the boot's law at
the readiness token; from it, `rcInit` and the crash token, the role invariant and the crash token's invariant
allocated, and every other law, proved or open. -/
theorem ant_rcLawsC (HO : antOpenLaws) (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : RunNames D N.γg)
    (γr γo : SID → GName) (γd : SID → RoleD) (hD : hraft_ant.wellFormed D) (hkit : D.kit = K.D) (hγK : N.γg = K.γs K.D.ns)
    (hcp : N.γg.cp = antCp) (k : Nat) (hk : k < K.D.ns) :
    antInv (antTc K D N h.2.2.2 γr γo γd).ac ∗ gprot.Inv N.γg ⊢
      antRcLaws (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) := by
  iintro #⟨Hai, HI⟩
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  have hkn : k < D.kit.ns := by rw [hkit]; exact hk
  have hik : (antTc K D N h.2.2.2 γr γo γd).ac.ids[k]? = some (sidOf (W64 ((k + 1 : Nat) : Int))) := by
    show N.γg.srvs[k]? = _
    rw [h.1]
    have := sidsUpTo_get D.kit.ns (k + 1) ⟨by omega, by omega⟩
    simpa using this
  have hk64 : k + 1 < 2 ^ 64 := by omega
  have hL : LinkSync (antTc K D N h.2.2.2 γr γo γd).ac :=
    lkC_linkSync _ N.γa rfl rfl (fun _ hp => hp)
  have hsz : AntSizes (antTc K D N h.2.2.2 γr γo γd).ac := antSizes_of _ D.kit.ns h.1 rfl hcp
  unfold antRcLaws
  iintro !> %rc %hrc
  obtain ⟨hhk, hss, hsp, hpvd⟩ := hrc
  have O := HO K D N h γr γo γd k rc hD hkit hγK hcp hk hhk hss hsp
  have hg1 : N.γg.g.term = 1 := by rw [h.2.1]; rfl
  iexists iprop(tokF N.γ (.ready (nameOf (sidOf (W64 ((k + 1 : Nat) : Int))))) ∗
    antRcInit γr γo γd N.γ.tie N.γ.tci N.γ (sidOf (W64 ((k + 1 : Nat) : Int))))
  have hbl : antInv (antTc K D N h.2.2.2 γr γo γd).ac ⊢
      bootLaw (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc)
        (bootP (antTc K D N h.2.2.2 γr γo γd).γ.g)
        ((antTc K D N h.2.2.2 γr γo γd).rcInit (sidOf (W64 ((k + 1 : Nat) : Int))))
        iprop(tokF N.γ (.ready (nameOf (sidOf (W64 ((k + 1 : Nat) : Int))))) ∗
          antRcInit γr γo γd N.γ.tie N.γ.tci N.γ (sidOf (W64 ((k + 1 : Nat) : Int)))) :=
    ant_bootLaw (antTc K D N h.2.2.2 γr γo γd).ac N.γa γr k _ hik hk64 hsz hg1
      (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl
      (antRcInit γr γo γd N.γ.tie N.γ.tci N.γ (sidOf (W64 ((k + 1 : Nat) : Int))))
  isplitr
  · iapply hbl
    iexact Hai
  iintro ⟨#Hrd, HrcI⟩ Hctok #Hdi
  ihave ⟨HrcI, Htie, HtieC, Hepx⟩ := antRcInit_open γr γo γd N.γ.tie N.γ.tci N.γ (sidOf (W64 ((k + 1 : Nat) : Int))) $$ HrcI
  imod roleSI_init N.γ N.γg γr γo γd rc (sidOf (W64 ((k + 1 : Nat) : Int))) ⊤ $$ [HrcI Hepx] with ⟨#Hsi, Hpvs, Htns⟩
  · iframe HrcI Hepx
  imod dghostVar_update (some rc.dur.pw) (N.γ.tie (sidOf (W64 ((k + 1 : Nat) : Int)))) none $$ Htie with Htie
  imod dghostVar_persist (N.γ.tie (sidOf (W64 ((k + 1 : Nat) : Int)))) 1 (some rc.dur.pw) $$ Htie with #Htie
  -- (#68 H2b, helper he: FC2) the commit tie, set to raft's commit index ghost
  imod dghostVar_update (some rc.dur.ci) (N.γ.tci (sidOf (W64 ((k + 1 : Nat) : Int)))) none $$ HtieC with HtieC
  imod dghostVar_persist (N.γ.tci (sidOf (W64 ((k + 1 : Nat) : Int)))) 1 (some rc.dur.ci) $$ HtieC with #HtieC
  imod inv_alloc antCrN ⊤ (srvCrashTok rc) $$ [Hctok] with #Hcr
  · inext; iexact Hctok
  ihave #Hctx : antLawCtx (antTc K D N h.2.2.2 γr γo γd) γr γo γd rc (sidOf (W64 ((k + 1 : Nat) : Int))) $$ []
  · unfold antLawCtx
    isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    isplitr; · iexact Hsi
    isplitr; · iexact Hcr
    isplitr; · iexact Hdi
    unfold tieF; iexact Htie
  imodintro
  have hel : ElAt rc (sidOf (W64 ((k + 1 : Nat) : Int))) N.γ N.γg (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) :=
    elAt_of rc _ N.γ N.γg γd (by rw [hhk]; rfl)
  have hresp : (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.net.resp =
      fun j m ok _ => respTok (antTc K D N h.2.2.2 γr γo γd).ac.γ j m ok := by
    show rc.hk.net.resp = _; rw [hhk]; rfl
  have hfit : ∀ (role : Str) (r : Nat), (role = follower ∨ role = candidate ∨ role = leader) →
      repFits (repOf (antSCV (antTc K D N h.2.2.2 γr γo γd).ac N.γa γr k (sidOf (W64 ((k + 1 : Nat) : Int))))
        (r + 1) (evRoleV role)) := by
    intro role r hr
    apply repFits_role _ _ _ (antSCV_name _ hsz N.γa γr k _ hik)
    rcases hr with rfl | rfl | rfl <;> first | decide | simp [follower, candidate, leader]
  -- (#68 H2b, helper hu: §12.6.2) raft's half of the live epoch at `none`, for `NewRaft`'s caller
  isplitr [Hpvs Htns]
  rotate_left
  · rw [hel.pv none, hel.tn false]; iframe Hpvs Htns
  unfold rcLaws
  isplitr
  · ipureintro
    exact ant_respLaw (antTc K D N h.2.2.2 γr γo γd).ac N.γa rfl rc _ (List.mem_of_getElem? hik) γd
      (by rw [hhk]; rfl) (by rw [hhk]; rfl) γr γo (by rw [hhk]; rfl) (by rw [hhk]; rfl) hel
  isplitr
  · iapply ant_roleLaw N.γg N.γ γr (γo (sidOf (W64 ((k + 1 : Nat) : Int)))) (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) rc _
      hel (antTc K D N h.2.2.2 γr γo γd).ac N.γa rfl k hik rfl rfl
    iframe Hsi HI Hcr Hdi Hai
  ihave #Hsync := ant_syncLaw _ sim_sync hL gprotN_antN N.γa γr rfl h.2.2.2 (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k _ hik hk64
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl hel rfl hresp hsz
    $$ [Hai HI Hrd Hsi Hcr Hdi]
  · rw [tcOf_rc]
    iframe Hai HI Hrd Hsi Hcr Hdi
  ihave #Hobs := ant_obsLaw _ sim_sync hL gprotN_antN N.γa γr rfl h.2.2.2 (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k _ hik hk64
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl hel rfl rfl hresp hfit
    $$ [Hai HI Hrd Hsi Hcr Hdi]
  · rw [tcOf_rc]
    iframe Hai HI Hrd Hsi Hcr Hdi
  have hnet : (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.net =
      (tracerHooks N.γ (fun _ _ => iprop(True)) (antCh D N h.2.2.2 γr γo γd).flight (antCh D N h.2.2.2 γr γo γd).done
        (antCh D N h.2.2.2 γr γo γd).chan (antCh D N h.2.2.2 γr γo γd).tie (antCh D N h.2.2.2 γr γo γd).tieC).net := by
    show rc.hk.net = _
    rw [hhk]; rfl
  ihave #Hrv := ant_rvLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl _ _ _ hnet rfl $$ [Hai HI Hrd]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    iexact Hrd
  ihave #Hpv := ant_pvLawE _ hL gprotN_antN N.γa γr rfl h.2.2.2 (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl rfl hel rfl hresp _ _ _ hnet hpvd
    $$ [Hai HI Hrd Hsi Hcr Hdi]
  · rw [tcOf_rc]
    iframe Hai HI Hrd Hsi Hcr Hdi
  ihave #Htn := ant_tnLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl (fun T => hel.led T) $$ [Hai HI Hrd]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    iexact Hrd
  have hns : (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.noSnap = true := by
    show rc.hk.noSnap = _
    rw [hhk]; rfl
  have hdone : rc.hk.net.done = fun j m γc ok rt => iprop(<pers> antDone N.γ j m γc ok rt) := by
    rw [hhk]; rfl
  -- (helper hj) the follower commit's record (`FolRec.lean`)
  ihave #Haf := ant_aeFol (antTc K D N h.2.2.2 γr γo γd).ac N.γa rfl rfl k _ hik rc hdone $$ [Hai HI]
  · iframe Hai HI
  have hboot : ∀ c, (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.commit.boot c ⊢
      iprop(False) := by
    intro c
    show rc.hk.commit.boot c ⊢ _
    rw [hhk]; exact .rfl
  have hn2 : 2 ≤ (antTc K D N h.2.2.2 γr γo γd).ac.γg.srvs.length := by
    show 2 ≤ N.γg.srvs.length
    rw [h.1, github_com.hashicorp.raft.examples.hraftnet.sidsUpTo_length]
    have := hD.2.1; omega
  ihave #Hae := ant_aeLaw _ hL gprotN_antN N.γa γr k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl _ _ _ hnet hns rfl hboot hn2
    (fun T => hel.led T) $$ [Hai HI Hrd Haf]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    rw [tcOf_rc]
    iframe Haf
  have HR : RxHyp (antTc K D N h.2.2.2 γr γo γd).ac N.γa γr k (sidOf (W64 ((k + 1 : Nat) : Int)))
      (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) :=
    { hL := hL, hE' := gprotN_antN, hlk := rfl, hik := hik, hk := hk64, hsz := hsz, hsc := rfl, hγ := rfl, hi := rfl,
      hcell := rfl, hfR := rfl
      hterm := fun j t => by show rc.hk.net.term j t = _; rw [hhk]; rfl
      hvote := fun c T li lt => by show rc.hk.net.vote c T li lt = _; rw [hhk]; rfl
      hreq := fun j m => by show rc.hk.net.req j m = _; rw [hhk]; rfl
      hfl := by show rc.hk.net.flight = _; rw [hhk]; rfl
      hchan := ⟨γd, by show rc.hk.net.chan = _; rw [hhk]; rfl⟩
      htn := fun j => by show rc.hk.net.tn j = _; rw [hhk]; rfl
      hdone := by show rc.hk.net.done = _; rw [hhk]; rfl }
  -- (helper hh) the reply reports: the append's and the vote's proved, the pre-vote's open
  have hresp' : ∀ j m ok rt, (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc).rc.hk.net.resp j m ok rt =
      respTok (antTc K D N h.2.2.2 γr γo γd).ac.γ j m ok := fun j m ok rt => by
    show rc.hk.net.resp j m ok rt = _; rw [hhk]; rfl
  -- (#68 H2b, helper hu: §12.6.2 W2) the pre-vote's reply report
  ihave #Hpvr := ant_pvRep _ N.γa γr k _ _ HR rfl hresp' hns hboot hn2 $$ [Hai HI Hrd]
  · iframe Hai HI Hrd
  ihave #HtC : tieCF (antTc K D N h.2.2.2 γr γo γd).ac.γ (sidOf (W64 ((k + 1 : Nat) : Int)))
      (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc).rc.dur.ci $$ []
  · rw [tcOf_rc, show (antTc K D N h.2.2.2 γr γo γd).ac.γ = N.γ from rfl]; unfold tieCF; iexact HtieC
  ihave #Haer := ant_aeRep _ N.γa γr k _ _ HR rfl hresp' hns hboot hn2
    (by show rc.hk.net.tieC = _; rw [hhk]; rfl) sim_replyAppendFailMoved_holds (by show rc.hk.net.hb = _; rw [hhk]; rfl)
    $$ [Hai HI Hrd HtC]
  · iframe Hai HI Hrd HtC
  ihave #Hrvr := ant_rvRep _ N.γa γr k _ _ HR rfl hresp' hns hboot hn2
    (by show ∀ j ∈ N.γg.srvs, j ≠ []; rw [h.1]; exact github_com.hashicorp.raft.examples.hraftnet.sidsUpTo_ne_nil _)
    $$ [Hai HI Hrd]
  · iframe Hai HI Hrd
  ihave #Hrr : antRepLaws (antTc K D N h.2.2.2 γr γo γd).ac
      (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) (antWa N.γ N.γg) $$ []
  · unfold antRepLaws; iframe Haer Hrvr Hpvr
  -- (#68 H2b, helper hz: §12.8.f G2) the receive path's sync, marking a closed window
  ihave #Hsy2 := ant_syncLaw2 _ sim_sync hL gprotN_antN N.γa γr rfl h.2.2.2 (γo (sidOf (W64 ((k + 1 : Nat) : Int))))
    (γd (sidOf (W64 ((k + 1 : Nat) : Int)))) k _ hik hk64
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl hel rfl hresp hsz
    $$ [Hai HI Hrd Hsi Hcr Hdi]
  · rw [tcOf_rc]
    iframe Hai HI Hrd Hsi Hcr Hdi
  -- (#68 H2b, helper ia: §12.8.f) the TimeoutNow reply's role from the role invariant (`AntOpenAt.rxTn` deleted)
  ihave #Hrx := ant_rxLaws _ N.γa γr k _ _ HR (γo (sidOf (W64 ((k + 1 : Nat) : Int)))) γd
    (by show rc.hk.net.chan = _; rw [hhk]; rfl) rc $$ [Hai HI Hrd Hrr Hsi Hsy2]
  · iframe Hai HI Hrd Hrr Hsi Hsy2
  ihave #HapF := ant_appFol (antTc K D N h.2.2.2 γr γo γd).ac N.γa rfl rfl k _ hik rc hdone $$ [Hai HI]
  · iframe Hai HI
  ihave #Hap := ant_applyLaw _ hL gprotN_antN N.γa γr rfl rfl k _ hik hk64 hsz
    (tcOf (antTc K D N h.2.2.2 γr γo γd) (W64 ((k + 1 : Nat) : Int)) rc) rfl rfl rfl
    (fun j m ok rt => by show rc.hk.net.resp j m ok rt = _; rw [hhk]; rfl) hns hboot hn2 $$ [Hai HI Hrd HapF]
  · isplitr; · iexact Hai
    isplitr; · iexact HI
    isplitr; · iexact Hrd
    rw [tcOf_rc]
    iexact HapF
  have HS := antSlHyp K D N h γr γo γd k rc hhk hik hk64 hsz hpvd
  have hsw := ant_stWriteLaw _ N.γa γr _ _ k _ (fun _ => iprop(True)) _ HS
  have hlw := ant_logWriteLaw _ N.γa γr _ _ k _ (fun _ => iprop(True)) _ HS
  have hld := ant_logDelLaw _ N.γa γr _ _ k _ (fun _ => iprop(True)) _ HS
  unfold slCtx at hsw hlw hld
  rw [show (antTc K D N h.2.2.2 γr γo γd).ac.γg = N.γg from rfl, tcOf_rc] at hsw hlw hld
  ihave #Hswr := O.xfer $$ Hctx
  iunfold antLawCtx at Hctx
  icases Hctx with ⟨#Hc1, #Hc2, #Hc3, #Hc4, #Hc5, #Hc6, #Hc7⟩
  ihave #Hsw := hsw $$ [Hswr]
  · iframe Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7 Hswr
  ihave #Hlw := hlw $$ []
  · iframe Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7
  ihave #Hld := hld $$ []
  · iframe Hc1 Hc2 Hc3 Hc4 Hc5 Hc6 Hc7
  isplitr; · iexact Hsync
  isplitr; · iexact Hobs
  isplitr; · iexact Hap
  rw [antTc_wa]
  isplitr
  · unfold txLaws
    isplitr; · iexact Hsync
    isplitr; · iexact Hae
    isplitr; · iexact Hrv
    isplitr; · iexact Hpv
    iexact Htn
  isplitr; · iexact Hrx
  isplitr; · iexact Hsw
  isplitr; · iexact Hlw
  isplitr; · iexact Hld
  -- (#68 H2b, helper he: FC2) the commit tie, set above; (helper hx: §12.8.e K1) the tie with the role invariant
  rw [hhk]; simp only [antTc, antT, antHooks, tracerHooks, antCh]; unfold tieX tieF tieCF
  isplitr; · iintro !>; iframe Htie; iexists rc; iexact Hsi
  iintro !>; iexact HtieC

/-! ## `antSrvLaws.law` -/

end proofs

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

set_option maxHeartbeats 2000000 in
/-- The concrete choices made at the start's heap are those made at any machine's (they name no heap-local
state). -/
theorem antTc_heap (K : HK GF) (D : hraft_ant.Deployment) (N : AntNm) (h : N.γg.cfgFixed = true)
    (γr γo : SID → GName) (γd : SID → RoleD) (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lheap : NaHeapGS Loc val GF)
    (Lgs : GoStateGS GF) (Lthr : ThreadGS GF) (Lcr : CrashGS GF) :
    antTc (hG := heapAt Lexts Lheap Lgs Lthr Lcr) K D N h γr γo γd = antTc (hG := hG) K D N h γr γo γd := by
  with_unfolding_all rfl

end heap

/-- **`antSrvLaws.law` from the open laws**: the prover allocates the per-server role names (`antRole_alloc`),
chooses `antCh`, gives each server its first state (`ant_chInit`), and at every heap the laws (`ant_rcLawsC`). -/
theorem antSrvLaws_of (HO : antOpenLaws) : antSrvLaws.law := by
  intro GF _ _ _ _ _ hG _ _ _ _ _ K D N h hD hkit hγK hcp
  have hns : D.kit.ns ≤ 255 := hD.1.ns_le
  have hnd : N.γg.srvs.Nodup := by rw [h.1]; exact sidsUpTo_nodup _ (by omega)
  imod (antRole_alloc (GF := GF) N.γg.srvs hnd) with ⟨%M, HM⟩
  iexists antCh D N h.2.2.2 (fun i => (M i).1) (fun i => (M i).2.1) (fun i => (M i).2.2)
  imodintro
  isplitl [HM]
  · iapply (BigSepL.bigSepL_impl (Φ := fun _ i => antRoleG (GF := GF) (M i))) $$ HM
    imodintro
    iintro %k %i %hk H
    iapply (ant_chInit D N h.2.2.2 (fun i => (M i).1) (fun i => (M i).2.1) (fun i => (M i).2.2) i)
    unfold antRoleG
    iexact H
  isplitr
  · dsimp only [antCh]; imodintro; itrivial
  isplitr
  · ipureintro; intro j o; rfl
  ipureintro
  intro Lexts Lheap Lgs Lthr Lcr j hj1 hj2
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h1 := ant_rcLawsC (hG := heapAt Lexts Lheap Lgs Lthr Lcr) HO K D N h (fun i => (M i).1) (fun i => (M i).2.1)
    (fun i => (M i).2.2) hD hkit hγK hcp k (by omega)
  rw [antTc_heap K D N h.2.2.2 (fun i => (M i).1) (fun i => (M i).2.1) (fun i => (M i).2.2) Lexts Lheap Lgs Lthr Lcr]
    at h1
  iintro ⟨#Hai, #HI, -⟩
  iapply h1
  isplitr; · iexact Hai
  iexact HI

end github_com.hashicorp.raft.examples.antithesis
end Perennial
