/- Lean-first (no Rocq counterpart).

**`run`'s loop resources at the start mode** (d4-hsc P10 piece 1, 2026-12-11; the P10 plan, #92 7608364206, rows 3-5):
* `applyResRL lent`: the apply thread's resources in restart form (`run`'s loop invariant), with the snapshot path's
  resources `srvSnapOwnL lent` (`SrvLentMode.lean`); at `none` today's `applyResR`'s rows;
* `applyAll.specSnapU lent`: **not a spec** (`applyAll.specSnapM lent` is the one), its two arms read as one
  statement over `srvSnapOwnL lent`, with the crash arm's two premises (the member's guarantee `SrvLent.memAt`, the
  snapshot above raft's restart commit) taken at both modes, so that `run`'s snapshot job has one proof
  (`applyAll.specSnapU_of_M`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopShutdown
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyAll

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-L. The CI term mirror never goes below the restored term. The term
carries a receipt through the delivered prefix. The initial zero record
is allowed only at the empty prefix. -/
def rnMirror (γ : RNNames GF) (rt : w64) (n : Nat) : IProp GF :=
  iprop(⌜uint.Z γ.t0 ≤ uint.Z rt⌝ ∗
    (⌜rt = W64 0 ∧ n = 0⌝ ∨ ∃ c : w64, committedAtTerm γ.node.cl srvClusterN rt c ∗ ⌜(n : Int) ≤ uint.Z c⌝))

instance rnMirror_persistent (γ : RNNames GF) (rt : w64) (n : Nat) :
    Persistent (rnMirror γ rt n) := by unfold rnMirror; infer_instance

/-- I-L. Read the delivered prefix from the driver before the Ready loop starts. -/
theorem rnMirror_seed (γ : RNNames GF) (A : List EntryModel) :
    rnLoopTok γ A ⊢ rnLoopTok γ A ∗ rnMirror γ γ.t0 A.length := by
  letI := srvStor (GF := GF) γ.node
  iintro H
  iunfold rnLoopTok at H
  icases H with ⟨%hs, %p, Hloop, %ht⟩
  iunfold rnLoopTokP at Hloop
  icases Hloop with ⟨%sent, %cums, %S, %ro, Hd, Hrest⟩
  iunfold rnDrv at Hd
  icases Hd with ⟨Hd, Hcfg⟩
  icases nodeDriver_hardStateCommitted γ.nl γ.node.cl srvClusterN (rnDrvSt γ A p S ro) $$ Hd
    with ⟨Hd, %hlen, #Hcomm⟩
  isplitl [Hd Hcfg Hrest]
  · iunfold rnLoopTok
    isplitr
    · ipureintro; exact hs
    iexists p
    isplitl [Hd Hcfg Hrest]
    · iunfold rnLoopTokP
      iexists sent, cums, S, ro
      isplitl [Hd Hcfg]
      · iunfold rnDrv; iframe Hd Hcfg
      iexact Hrest
    ipureintro; exact ht
  change ((srvLE γ.srv A).length : Int) ≤ uint.Z p.Commit' at hlen
  rw [srvLE_length] at hlen
  iunfold rnMirror
  isplitr
  · ipureintro; exact Int.le_refl _
  rw [← ht]
  icases Hcomm with (%hz | #Hc)
  · ileft; ipureintro
    change p = hsZero at hz
    rw [hz] at hlen ⊢
    have hzero : uint.Z hsZero.Commit' = 0 := by simp
    exact ⟨rfl, by omega⟩
  iright; iexists p.Commit'
  isplitr
  · iExactEq Hc; rfl
  ipureintro; omega

/-- I-L. The receipt for the larger term need not reach the new prefix.
Use the Ready receipt to cover the full prefix at that term. -/
theorem rnMirror_next (γ : RNNames GF) (old rt : w64) (m n : Nat) :
    rnMirror γ old m ∗ rnRtOk γ rt n ⊢
      rnMirror γ (rtMax old rt) n ∗ ⌜0 < n → rtMax old rt ≠ W64 0⌝ := by
  iintro ⟨#Hprev, #Hjob⟩
  iunfold rnMirror at Hprev
  icases Hprev with ⟨%ho, #Hprev⟩
  ihave #Hnow := Hjob
  iunfold rnRtOk at Hnow
  icases Hnow with ⟨%hz, #Hnow⟩
  have hf : uint.Z γ.t0 ≤ uint.Z (rtMax old rt) := by unfold rtMax; split <;> omega
  have hr : uint.Z rt ≤ uint.Z (rtMax old rt) := by unfold rtMax; split <;> omega
  have hnz : 0 < n → rtMax old rt ≠ W64 0 := by
    intro hn
    apply rtMax_ne0
    by_cases hrt : rt = W64 0
    · have ht := (hz hrt).resolve_left (by omega)
      left; intro h; rw [h] at ho; apply ht; word
    exact Or.inr hrt
  isplitr
  · iunfold rnMirror
    isplitr
    · ipureintro; exact hf
    by_cases hzero : rtMax old rt = W64 0
    · ileft; ipureintro
      exact ⟨hzero, Nat.eq_zero_of_not_pos (fun h => hnz h hzero)⟩
    ihave #Hterm : iprop(∃ d : w64, committedAtTerm γ.node.cl srvClusterN (rtMax old rt) d) $$ []
    · unfold rtMax
      split
      · icases Hnow with (⟨%he, -⟩ | ⟨%c, #Hc, -⟩)
        · exfalso; word
        iexists c; iexact Hc
      · icases Hprev with (%he | ⟨%c, #Hc, -⟩)
        · exfalso; apply hzero; unfold rtMax; split <;> first | contradiction | exact he.1
        iexists c; iexact Hc
    icases Hterm with ⟨%d, #Hd⟩
    iright
    by_cases hn : 0 < n
    · iapply rnRtOk_cover γ rt (rtMax old rt) d n hn hf hr $$ [$Hjob $Hd]
    iexists d; iframe Hd; ipureintro
    have : n = 0 := by omega
    rw [this]; word
  ipureintro; exact hnz

/-- **`applyResR` at the start mode**: the snapshot path's resources `srvSnapOwnL lent` (at `none` `applyResR`'s text, by
`rfl`; stated there, `EtcdServer__run.lean` being a proof module). -/
def applyResRL (lent : Option (SrvLent GF)) (K : AuthC) (C : ApplyCtx GF) (k0 : Nat) (rp : RestartPt) (A : List EntryModel)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (I-L; option (b) C3, 2026-12-14) the server's CI and hook predicates, and the persistent mirror row the batch's
    -- kits come from (`run_job_body`'s `hKit`/`hNext`; default none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (MirK : RNNames GF → w64 → Nat → IProp GF := fun _ _ _ => iprop(True))
    -- (I-L; D1b, 2026-12-14; ledger "Amendment D1 run loop") the batch lock's data family of a backend generation by its
    -- tag (`isServerC`'s `TMs`, and the snapshot path's stop channels `srvSnapOwnL`'s), at the row's current generation
    -- `tag` (existential: a snapshot job moves it to `some j`, a batch keeps it; default `metaTMR cl` at every tag)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : IProp GF :=
  iprop(∃ (B : ApplyBe GF) (tag : Option Nat) (st : ApplyState) (ai at' a t : w64) (cs : Loc) (x : apply.ApplyKV)
      (sa : auth.AuthState) (g : w64),
    -- (I-L; D67 lead 10) with the location tie `ci.be = s.be` at the current backend (`srvBeTie`)
    ⌜beSucc C.γ C.E B.γ B.E ∧ srvBeTie B.E B.b⌝ ∗ isServerC K C.s B.γ C.ci B.TM B.E C.ρ C.γr (links C.γr k0 C.ρ.lw) (prs C.γr k0 B.γ.ph.ls)
      (CIPc C.γr.raft.raft.cl) HkS (TMt C.γr.raft.raft.cl tag)
      (SrvLent.tmhOpt lent (TMt C.γr.raft.raft.cl tag) (TMht C.γr.raft.raft.cl tag)) ∗
    epAppliedIAddr C.ep ↦ ai ∗ epAppliedTAddr C.ep ↦ at' ∗ epConfState C.ep cs ∗
    epCsAt C.ρ.raft C.rn.k0 (ghostOf rp A) cs ∗
    srvSnapState C.s C.ep C.ms C.γs ai (W64 0) ∗ applyThreadOpt B.γ qo st ∗ applyBackend B.γ C.ci B.b ∗ ciApplying C.ci a t ∗
    srvLgReader C.s ∗ srvBemuReaderAt C.s C.E.γbe C.E.γlv ∗ srvWgReader C.s ∗ mvcc.api.mvccReaders B.E.γ 1 ∗
    srvApplyKVC K C.s B.E C.γw B.γ C.ρ.lw x sa (be C.s B.E C.ρ.lw) (Chan B.γ C.ρ.lw) ∗
    srvAppliedOwn C.γr g ∗ appliedLogAt C.γr g x.log ∗ kvRunM C.γr C.ai₀ C.c₀ (ghostOf rp A) x sa ∗
    srvRestRM B.E C.γr k0 rp A ∗ srvApRes C.s C.γr k0 (ghostOf rp A) ∗ srvRLogLb C.ρ.raft rp.A₀ ∗
    (∃ kv : GoInterface, srvKVAddr C.s ↦□ kv ∗ □ mvcc.api.isMvcc kv B.E.γ ∗ ⌜kv = B.E.kv⌝) ∗
    srvWalAt lent C.rn C.s (1 : Qp).half C.γr ∗
    (∃ w : Nat, srvWTTaken C.wt.cnt w ∗ ⌜clusterNoSnap C.γr.raft.raft.cl → uint.nat ai ≤ w⌝) ∗
    acTok C.γr.raft K (ciEff B.γ st.k) ∗
    srvSnapOwnL lent C.s C.ci B.E C.γr B.γ g (TMt C.γr.raft.raft.cl tag) (TMht C.γr.raft.raft.cl tag) ∗ monoNatAuthOwn C.γr.cursor 1 A.length ∗ epReplayCfg C.ep C.γr.raft rp.A₀.length A.length ∗
    -- (C3) the load row at the mirror (`ciLoadSupC`), beside the mirror's rows
    (∃ rtm : w64, ciRaftTerm B.γ.ci rtm ∗ rnMirror C.rn rtm A.length ∗ MirK C.rn rtm A.length ∗
      ciLoadSupC (CIPc C.γr.raft.raft.cl B.γ.reg B.γ.dn) C.γr.raft.raft.cl B.γ st rtm) ∗
    ⌜loopOk B.γ st ai ∧ uint.Z ai = uint.Z C.ai₀ + A.length ∧ ciJ (ciEff B.γ st.k) C.c₀ g ∧
      uint.Z g ≤ uint.Z (ciEff B.γ st.k) ∧
      lastTermIs A at' ∧
      uint.Z g = uint.Z C.ai₀ + (ghostOf rp A).length ∧ rp.b ≤ A.length ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      uint.Z C.ai₀ + rp.A₀.length ≤ uint.Z (ciEff B.γ st.k) ∧
      uint.Z C.ai₀ + rp.A₀.length + 1 < 2 ^ 64⌝)

/-- I-L. (ledger "Amendment D1 run loop") **The snapshot job's raft-term certificate** (`run_job_snapC`'s `hRtC`):
the mirror after the job's `SetRaftTerm` (`rtMax rtm rt`, nonzero: a snapshot has a nonempty log), with its receipt
`rnMirror` through the snapshot's index `j` and the mirror row `MirK` there, certifies the reloaded pair
(`applyAll.specSnapM`'s `□ RtC cl j`). Trivial at the default `RtC = True` (`runRtCLaw_true`); the saved instance
(`RtC := srvRtCert`, `MirK := savedMirK g`) from `rnMirror`'s committed arm. -/
def runRtCLaw (MirK : RNNames GF → w64 → Nat → IProp GF) (RtC : Cluster → w64 → w64 → IProp GF) : Prop :=
  ∀ (γn : RNNames GF) (rt j : w64), rt ≠ W64 0 →
    rnMirror γn rt (uint.nat j) ∗ MirK γn rt (uint.nat j) ⊢ □ RtC γn.node.cl j rt

theorem runRtCLaw_true (MirK : RNNames GF → w64 → Nat → IProp GF) :
    runRtCLaw (GF := GF) MirK (fun _ _ _ => iprop(True)) := by
  intro γn rt j _
  iintro -
  imodintro; ipureintro; trivial

/-- I-L. (ledger "Amendment D1 run.spec") **The batch's kits from the mirror row** (`run_job_body`'s and
`run_job_snapC`'s `hKit`, as `run.wp_proofLink`'s law): the triple kit at `Tripc` and the raise kit at `CIPc`.
Default `runKitLaw_default` (`runKit_default`); the saved instance `savedMirK_kit`. -/
def runKitLaw (MirK : RNNames GF → w64 → Nat → IProp GF) (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF) : Prop :=
  ∀ (γ : ApplyNames) (γn : RNNames GF) (rtm : w64) (n : Nat),
    MirK γn rtm n ⊢ ciTripKit (Tripc γn.node.cl) γn.node.cl γn rtm ∗ ciRaiseKit (CIPc γn.node.cl γ.reg γ.dn) γn rtm

theorem runKitLaw_default : runKitLaw (GF := GF) (fun _ _ _ => iprop(True)) srvCITriple0 srvCIP := by
  unfold runKitLaw
  intro γA γn rtm n
  exact runKit_default γn.node.cl γA.reg γA.dn γn rtm n

/-- I-L. (ledger "Amendment D1 run.spec") **The mirror row after a batch** (`hNext`). Default
`runNextLaw_default`; the saved instance `savedMirK_next`. -/
def runNextLaw (MirK : RNNames GF → w64 → Nat → IProp GF) : Prop :=
  ∀ (γn : RNNames GF) (old r : w64) (m n : Nat), MirK γn old m ∗ rnRtOk γn r n ⊢ MirK γn (rtMax old r) n

theorem runNextLaw_default : runNextLaw (GF := GF) (fun _ _ _ => iprop(True)) := by
  unfold runNextLaw
  intro γn old r m n
  exact runNext_default γn old r m n

/-- I-L. (ledger "Amendment D1 run.spec") **The mirror row's seed** (`run.wp_proofLink`'s `hSeed`): before the
Ready loop starts, the loop token at Go's start log `A` (a prefix of the backend's ghost log `γn.a0`) and the
caller's seed resource `MirS γ γn` (`run.spec`'s, at the apply names `γ`: ledger "Amendment D1 run channel and
row") give the row at the restored term `γn.t0`. Default
`runSeedLaw_true` (`MirK`, `MirS` both `True`); the saved instance from `savedMirK_seed` (`MirS γn` the boot's
committed fact and seal, with `0 < |γn.a0| → γn.t0 ≠ 0`). -/
def runSeedLaw (MirK : RNNames GF → w64 → Nat → IProp GF) (MirS : ApplyNames → RNNames GF → IProp GF) : Prop :=
  ∀ (γ : ApplyNames) (γn : RNNames GF) (A : List EntryModel), A <+: γn.a0 →
    rnLoopTok γn A ∗ MirS γ γn ⊢ rnLoopTok γn A ∗ MirK γn γn.t0 A.length

theorem runSeedLaw_true : runSeedLaw (GF := GF) (fun _ _ _ => iprop(True)) (fun _ _ => iprop(True)) := by
  unfold runSeedLaw
  intro γ γn A _
  iintro ⟨H, -⟩
  isplitl [H]
  · iexact H
  ipureintro; trivial

/-- I-L. At run entry the apply thread and the Ready loop describe the same restart.
The saved mirror covers the entire recovered log, even when Go starts
applying at an earlier snapshot. -/
def runLoadLaw (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (MirK : RNNames GF → w64 → Nat → IProp GF) : Prop :=
  ∀ (γ : ApplyNames) (γn : RNNames GF) (st : ApplyState) (rt : w64) (n : Nat),
    (st.k = W64 0 → γ.m0.1 ≠ W64 0 → uint.Z γ.m0.1 ≤ (γn.a0.length : Int)) →
    ciLoadSup γn.node.cl γ st ∗ MirK γn rt n ⊢
      ciLoadSupC (CIPc γn.node.cl γ.reg γ.dn) γn.node.cl γ st rt

theorem runLoadLaw_srv (MirK : RNNames GF → w64 → Nat → IProp GF) :
    runLoadLaw (GF := GF) srvCIP MirK := by
  intro γ γn st rt n _
  iintro ⟨#Hsup, -⟩
  iapply ciLoadSupC_of_sup γn.node.cl γ st rt $$ Hsup

/-- I-L. With zero starting offset, a cold CI loads at the end of the
recovered log. The mirror itself is indexed by the delivered prefix. -/
theorem runLoadLaw_start {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {MirK : RNNames GF → w64 → Nat → IProp GF} (hLS : runLoadLaw CIPc MirK)
    (γ : ApplyNames) (γn : RNNames GF) (st : ApplyState) (n : Nat) (cl : Cluster)
    (A : List EntryModel) (ai g : w64) (hcl : γn.node.cl = cl)
    (ha : γn.a0 = A) (hz : ai = W64 0)
    (hce : g = ciEff γ st.k) (hg : uint.Z g = uint.Z ai + A.length) :
    ciLoadSup cl γ st ∗ MirK γn γn.t0 n ⊢ ciLoadSupC (CIPc cl γ.reg γ.dn) cl γ st γn.t0 := by
  subst cl
  apply hLS γ γn st γn.t0 n
  intro hk _
  rw [hce, hk, hz] at hg
  rw [show ciEff γ (W64 0) = γ.m0.1 by unfold ciEff; rw [ite_eq_left rfl]] at hg
  rw [ha]
  have hz0 : uint.Z (W64 0) = 0 := by word
  rw [hz0, Int.zero_add] at hg
  exact Int.le_of_eq hg

/-- I-L. (ledger "Amendment D1 run.spec") **The expiry arm's revocation at the server's families**
(`run.wp_proofLink`'s `hRevL`): the open case `srvRevokeOpen` (`lease.runCfg`'s revocable conjunct) gives
`revokeExpiredLeases`'s triple over the fields at the hook predicate `HkS` and the batch-lock family of any
generation. Holds at every `HkS`/`TMt` (`runRevokeLaw_any`, from `srvRevokeOpen_spec`: `revokeExpiredLeases.spec`
quantifies both, its proof reads neither field); `runRevokeLaw_default` is its default instance. -/
def runRevokeLaw (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMt : Cluster → Option Nat → TMFam GF) : Prop :=
  srvRevokeOpen (GF := GF) (hG := hG) →
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (cl : Cluster) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (v : SrvFields) (γr : ReadNames) (γg : GoNames)
    (γcx : context.ContextNames) (rv : RunFields) (SP : IProp GF) (ls : GoSlice)
    (PrW : GMap GoString backend.BktData → IProp GF) (tag : Option Nat)
    -- (ledger "Amendment D1 held family, layer 2") at any held family
    (TMh : ApplyNames → TMFam GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvFieldsAtM s γ ci cl TM E ρ v (PrW := PrW) (HkS := HkS) (TMs := TMt cl tag) (TMh := TMh) ∗ srvRunFieldsAt s γr γg γcx rv SP ∗
      lease.expiredLeases (srvGrantGuard E.lg ρ.kv.au) ls ∗
      srvRevokeCtx s E ρ γr γg ∗ ⌜ρ.rd.kv.lm = .revocable ∧ srvRevokeLevels (GF := GF)⌝ ∗
      □ srvExpirySupport s E ρ ∗
      threadTok }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"revokeExpiredLeases")) (Val #ls))
  {{ RET #(); threadTok }}

/-- (ledger "Amendment D1 revoke and reload certificate") **`runRevokeLaw` at any families**: the open case is
`revokeExpiredLeases`'s triple over the fields at any `HkS` and `TMs` (its proof reads neither). -/
theorem runRevokeLaw_any (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (TMt : Cluster → Option Nat → TMFam GF) :
    runRevokeLaw (GF := GF) (hG := hG) HkS TMt := by
  unfold runRevokeLaw
  intro h s γ ci cl TM E ρ v γr γg γcx rv SP ls PrW tag TMh
  exact srvRevokeOpen_spec h s γ ci cl TM E ρ v γr γg γcx rv SP ls PrW HkS (TMt cl tag) TMh

theorem runRevokeLaw_default :
    runRevokeLaw (GF := GF) (hG := hG) hookSpec (fun cl _ => @metaTMR _ _ _ _ _ cl) :=
  runRevokeLaw_any _ _

/-- The snapshot job also knows that the receiver and the elected sender
are distinct. Only the pure premise of the job changes. The loop, the
batch job, and the stop handler still use the original mode. -/
def SrvLent.forInstall (L : SrvLent GF) : SrvLent GF :=
  { L with Mem := fun s γr nid c0 => L.Mem s γr nid c0 ∧
      ∀ id, γr.raft.raft.cl.leaderIds ≠ GMap.listToSet [id] }

def SrvLent.forInstallOpt : Option (SrvLent GF) → Option (SrvLent GF)
  | none => none
  | some L => some L.forInstall

/-- **`applyAll.specSnapM lent`'s arms as one statement** (see the file header; `specSnapU_of_M`). -/
abbrev EtcdServer.applyAll.specSnapU (lent : Option (SrvLent GF))
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    -- (D1, ledger "Amendment D1 applyAll.specSnapM") `specSnapM`'s
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMt : Cluster → Option Nat → TMFam GF := fun cl _ => @metaTMR _ _ _ _ _ cl)
    (tag0 : Option Nat := none)
    (RtC : Cluster → w64 → w64 → IProp GF := fun _ _ _ => iprop(True))
    -- (ledger "Amendment D1 run channel and row") `specSnapM`'s
    (be : Loc → apply.AEnv GF → GName → IProp GF := srvBeOwn)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    -- (ledger "Amendment D1 held family") the stop channels' held-lock family, by tag (default `TMt`'s)
    (TMht : Cluster → Option Nat → ApplyNames → TMFam GF := fun cl tag _ => TMt cl tag) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (k0 : Nat) (b : GoInterface) (ep ap : Loc) (es : GoSlice) (sn : Loc)
    (sv : SnapshotM) (rac nc : GoChan) (st : ApplyState) (ai at0 a t : w64) (cs : Loc)
    (x : apply.ApplyKV) (A : List EntryModel) (mst : Loc) (γs : MemStorNames) (γp : WTNames)
    (γnc : NotifyNames) (w : Nat) (nid : w64) (nk : GName) (q : Qp) (γn : RNNames GF) (rt : w64) (n : Nat)
    (sa : auth.AuthState)
    (g : w64) (r0 : apply.RestM) (rtm : w64),
    SrvLent.memAt lent s γr nid γn.commit0 →
    (∀ id, γr.raft.raft.cl.leaderIds ≠ GMap.listToSet [id]) →
    γn.commit0 < uint.nat sv.Metadata'.Index' →
  rtMax rtm rt ≠ W64 0 →
  E.authMode ≠ .any →
  uint.Z ai ≤ uint.Z g → uint.Z g < uint.Z sv.Metadata'.Index' →
  uint.Z sv.Metadata'.Index' < 2 ^ 61 →
  (γr.raft.raft.boot.length : Int) ≤ uint.Z sv.Metadata'.Index' →
  uint.Z g = A.length → uint.Z (ciEff γ st.k) ≤ uint.Z g →
  uint.Z st.p ≤ uint.Z g →
  (∀ k, (r0.mem !! k).map apply.MemberM.peerURLs =
    ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).map apply.MemberM.peerURLs) →
  r0.bk = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk →
  γr.raft = ⟨γr.raft.raft, [], W64 0⟩ → γr.kv.c0 = W64 0 →
  γr.kv.ch0 = apply.alarmChain E.authOn false false → γr.kv.log0 = [[], []] →
  γn.node = γr.raft.raft → uint.nat sv.Metadata'.Index' = n → γn.snap0 ≤ n →
  ¬ clusterNoSnap γr.raft.raft.cl →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ciRaftTerm γ.ci rtm ∗
      isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl)
        (HkS := HkS) (TMs := TMt γr.raft.raft.cl tag0)
        (TMh := SrvLent.tmhOpt lent (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0)) ∗ isServerApplyAll s γr ∗
        srvMemberIDAddr s ↦□ nid ∗
      taEntriesAddr ap ↦□ es ∗ es ↦*□ ([] : List Loc) ∗
      taSnapshotAddr ap ↦□ sn ∗ ownSnapM sn DFrac.discard sv ∗
      (letI := srvStor (GF := GF) γr.raft.raft; iprop(snapshotCert γr.raft.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists) ∗
        nodeSnapLocal γr.raft.raft.cl nid sv.Metadata'.Index')) ∗
      taNotifycAddr ap ↦□ nc ∗
      isNotify2 γnc nc (rnSnapSent1 γn.wal γn.walK.γc sv.Metadata'.Index') iprop(True) ∗
      notifyRcvN γnc 0 ∗
      taRaftAdvancedCAddr ap ↦□ rac ∗
      rnAdvChan rac (letI := srvStor (GF := GF) ρ.raft.raft
        iprop(nodeAppliedLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
          nodeCommitLb ρ.raft.raft.cl nk (uint.nat sv.Metadata'.Index') ∗
          srvFrozenAt γs (uint.nat sv.Metadata'.Index') ∗
          srvFrozenBelow γs (uint.nat sv.Metadata'.Index') ∗
          rnWalHanded γn (uint.nat sv.Metadata'.Index'))) ∗
      taRaftTermAddr ap ↦□ rt ∗ taReplayField ap ∗ rnRtOk γn rt n ∗ srvMergeAttachment s γr γn ∗ monoNatAuthOwn γr.cursor 1 n ∗ (∃ p : Loc, epReplayConfAddr ep ↦ p) ∗
      epAppliedIAddr ep ↦ ai ∗ epAppliedTAddr ep ↦ at0 ∗ epConfState ep cs ∗
      srvSnapState s ep mst γs ai (W64 0) ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
      ciApplying ci a t ∗ srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
      srvApplyKVM s E ρ.wait γ ρ.lw x sa (be s E ρ.lw) (Chan γ ρ.lw) ∗ srvAppliedOwn γr g ∗ appliedLogAt γr g x.log ∗
      srvWTPool E γp ∗ srvWTTaken γp.cnt w ∗ kvAppliedM γr.raft γr.kv A x sa ∗ srvRestRpM E γr A r0 ∗
      srvApRes s γr k0 A ∗ (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E.γ ∗ ⌜kv = E.kv⌝) ∗
      rnWalTokA γn (srvRAddr s) q (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent) ∗
      srvSnapOwnL lent s ci E γr γ g (TMt γr.raft.raft.cl tag0) (TMht γr.raft.raft.cl tag0) ∗
      □ (∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (D : backend.Data),
        ⌜ciKeys P ∧ metaIs D π.m0 ∧ metaRaftTermOf D = π.rk0 ∧ π.bwb = γB.wb ∧ π.bopn = γB.opn ∧ π.hkc = γB.hkc⌝ -∗
        backend.hkOwn γB (backend.hkData P D) -∗ backend.bFresh γB -∗
        backend.hkOwn γB (backend.hkData P D) ∗ backend.bFresh γB ∗
        ∀ (Ir' : IProp GF) (Q' : w64 → IProp GF) (W : IProp GF) (b : Loc),
          backend.isBackend γB P W
            (batchLockInv (γ.withPh π) (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')) π γB P Ir' Q')) b -∗
          metaSlot γB P b -∗
          applyMetaAt (γ.withPh π) γB P b (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)) ∗
      ciRaiseKit (CIPc γr.raft.raft.cl γ.reg γ.dn) γn rtm ∗
      □ RtC γr.raft.raft.cl sv.Metadata'.Index' (rtMax rtm rt) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyAll")) (Val #ep))
      (Val #ap))
  {{ RET #();
      ∃ (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (E' : apply.AEnv GF) (b' : GoInterface)
        (st' : ApplyState) (A' : List EntryModel) (cs' : Loc),
        ⌜beSucc γ E γ' E'⌝ ∗
        ciRaftTerm γ'.ci (rtMax rtm rt) ∗ monoNatAuthOwn γr.cursor 1 n ∗ epReplayConfAddr ep ↦ (null : Loc) ∗ isServerM s γ' ci TM' E' ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ'.ph.ls)
          (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
          (TMh := SrvLent.tmhOpt lent (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
            (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))) ∗ srvApRes s γr k0 A' ∗
        srvRLogLb γr.raft A' ∗
        epAppliedIAddr ep ↦ sv.Metadata'.Index' ∗ epAppliedTAddr ep ↦ sv.Metadata'.Term' ∗
        epConfState ep cs' ∗ epCsAt ρ.raft γn.k0 A' cs' ∗
        srvSnapState s ep mst γs sv.Metadata'.Index' (W64 0) ∗ applyThreadOpt γ' qo st' ∗
        applyBackend γ' ci b' ∗ ⌜srvBeTie E' b'⌝ ∗ ciApplying ci a t ∗
        srvLgReader s ∗ srvGoRes s ∗ mvcc.api.mvccReaders E'.γ 1 ∗ srvBemuReaderAt s E.γbe E.γlv ∗
        srvAppliedOwn γr sv.Metadata'.Index' ∗ appliedAtLeast γr sv.Metadata'.Index' ∗
        srvWTTaken γp.cnt w ∗
        (∃ x' : apply.ApplyKV, srvApplyKVM s E' ρ.wait γ' ρ.lw x' (kvAuth γr.kv A') (be s E' ρ.lw) (Chan γ' ρ.lw) ∗
          appliedLogAt γr sv.Metadata'.Index' x'.log ∗
          kvAppliedM γr.raft γr.kv A' x' (kvAuth γr.kv A') ∗ srvRestM E' γr k0 A') ∗
        (∃ kv : GoInterface, srvKVAddr s ↦□ kv ∗ □ mvcc.api.isMvcc kv E'.γ ∗ ⌜kv = E'.kv⌝) ∗ rnWalTokA γn (srvRAddr s) q (SrvLent.ownOpt lent) (SrvLent.cbOpt lent) (SrvLent.hnOpt lent) ∗
        srvSnapOwnL lent s ci E' γr γ' sv.Metadata'.Index' (TMt γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index')))
          (TMht γr.raft.raft.cl (some (uint.nat sv.Metadata'.Index'))) ∗
        ⌜loopOkL γ' st' sv.Metadata'.Index' ∧ ciEff γ' st'.k = sv.Metadata'.Index' ∧
          A <+: A' ∧ (γr.raft.pre ++ A').length = uint.nat sv.Metadata'.Index' ∧
          lastTermIs A' sv.Metadata'.Term'⌝ }}

/-- Jobs that do not need the Raft fact can ignore it. -/
theorem EtcdServer.applyAll.specSnapM_forInstall (lent : Option (SrvLent GF))
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat} {RtC : Cluster → w64 → w64 → IProp GF}
    {be : Loc → apply.AEnv GF → GName → IProp GF} {Chan : ApplyNames → GName → apply.KChan GF}
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    (h : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) lent links prs qo CIPc HkS TMt tag0 RtC be Chan TMht) :
    EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (SrvLent.forInstallOpt lent)
      links prs qo CIPc HkS TMt tag0 RtC be Chan TMht := by
  cases lent with
  | none => exact h
  | some L =>
    intro s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa g r0 rtm hm
    exact h s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa g r0 rtm hm.1

/-- Read the job at the strengthened member premise uniformly in both modes. -/
theorem EtcdServer.applyAll.specSnapU_of_M (lent : Option (SrvLent GF))
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMt : Cluster → Option Nat → TMFam GF} {tag0 : Option Nat} {RtC : Cluster → w64 → w64 → IProp GF}
    {be : Loc → apply.AEnv GF → GName → IProp GF} {Chan : ApplyNames → GName → apply.KChan GF}
    {TMht : Cluster → Option Nat → ApplyNames → TMFam GF}
    (h : EtcdServer.applyAll.specSnapM (GF := GF) (hG := hG) (SrvLent.forInstallOpt lent) links prs qo CIPc HkS TMt tag0 RtC be Chan TMht) :
    EtcdServer.applyAll.specSnapU (hG := hG) lent links prs qo CIPc HkS TMt tag0 RtC be Chan TMht := by
  cases lent with
  | none =>
    intro s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa g r0 rtm
      _ _ _
    exact h s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa g r0 rtm
  | some L =>
    intro s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa g r0 rtm
      hm hremote hc
    exact h s γ ci TM E ρ γr k0 b ep ap es sn sv rac nc st ai at0 a t cs x A mst γs γp γnc w nid nk q γn rt n sa g r0 rtm
      ⟨hm, hremote⟩ hc

end defs

end EtcdGrove
end Perennial
