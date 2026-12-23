/- Both stable views use the same requested log. Publish once past both bounds. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthFloorLink
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseMemberFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.KvMemberFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KvFloorName
public import Proof.go_etcd_io.etcd.client.v3.KVServiceV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVCongrOn

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProgramLogic Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open authon
/-- The served auth store belongs to this generation. Its publication floor and
history use the stable names at the original client address. -/
def serveAuthLink (Γ : DistView) (mid : w64) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ γa : auth.AuthNames, ⌜E.authMode = .on γa⌝ ∗ stableHist (Γ.au mid) Γ.kv ∗
    floorLive (Γ.au mid) Γ.kv γa)

instance serveAuthLink_persistent (Γ : DistView) (mid : w64) (E : apply.AEnv GF) :
    Persistent (serveAuthLink Γ mid E) := by unfold serveAuthLink; infer_instance

section global
variable [G : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

def memberAuthRest (au : Bool) (Γ : DistView) (mid : w64) : IProp GF :=
  bif au then iprop(stableHist (Γ.au mid) Γ.kv ∗ ∃ H, memberFloor (Γ.au mid) Γ.kv H) else iprop(True)

def memberLeaseRest (Γ : DistView) (mid : w64) : IProp GF :=
  if Γ.kv.lm = .none then iprop(True) else
    iprop(leaseview.stable (Γ.ls mid) Γ.kv ∗ ∃ H, leaseview.member (Γ.ls mid) Γ.kv H)

/-- The member's KV floor at rest, between two generations, at its stable name `g` (`none`: it keeps none). -/
def memberKvRest (g : Option GName) (Γ : DistView) : IProp GF :=
  match g with
  | none => iprop(True)
  | some γ => iprop(∃ H, kvfloor.member γ Γ.kv H)

/-- A fresh authority for the KV floor `g`: what a caller of the cluster's start allocates for each member, before
the cluster's names exist (`memberKvRest_first`). -/
def kvFloorFresh (g : Option GName) : IProp GF :=
  match g with
  | none => iprop(True)
  | some γ => monoNatAuthOwn γ 1 0

omit hG in
theorem kvFloorsFresh_none {α : Type} (xs : List α) (id : Nat → w64) :
    ⊢ [∗list] i ↦ _x ∈ xs, kvFloorFresh (GF := GF) (noFloor (id i)) := by
  refine BigSepL.bigSepL_emp.2.trans (BigSepL.bigSepL_mono fun _ => ?_)
  simp only [noFloor, kvFloorFresh]
  iintro -; itrivial

omit hG in
/-- **A KV floor for every member**, before the cluster's names exist. -/
theorem kvFloorsFresh_alloc (ids : List w64) (hnd : ids.Nodup) :
    ⊢ |==> ∃ kf : w64 → Option GName, ⌜∀ id ∈ ids, ∃ γ, kf id = some γ⌝ ∗
        [∗list] id ∈ ids, kvFloorFresh (GF := GF) (kf id) := by
  induction ids with
  | nil =>
    imodintro; iexists noFloor
    isplitr
    · ipureintro; exact fun _ h => absurd h List.not_mem_nil
    iapply BigSepL.bigSepL_nil.2; iempintro
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    imod ih hnd.2 with ⟨%kf, %hkf, Hs⟩
    imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γ, Ha, -⟩
    imodintro
    iexists fun id => if id = x then some γ else kf id
    isplitr
    · ipureintro
      intro id hid
      by_cases e : id = x
      · exact ⟨γ, if_pos e⟩
      · simp only [if_neg e]; exact hkf id ((List.mem_cons.1 hid).resolve_left e)
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · simp only [↓reduceIte, kvFloorFresh]; iexact Ha
    iapply (BigSepL.bigSepL_mono (fun {i id} h => ?_)) $$ Hs
    have hne : id ≠ x := fun e => hnd.1 (e ▸ List.mem_of_getElem? h)
    simp only [if_neg hne]
    iintro H; iexact H

omit hG in
/-- The same by the members' positions. -/
theorem kvFloorsFresh_idx {α : Type} (xs : List α) (ids : List w64) (h : ids.length = xs.length)
    (kf : w64 → Option GName) :
    ([∗list] id ∈ ids, kvFloorFresh (GF := GF) (kf id)) ⊢
      [∗list] i ↦ _x ∈ xs, kvFloorFresh (kf (ids.getD i (W64 0))) := by
  induction ids generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .rfl
    | cons => simp at h
  | cons id ids ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      iintro H
      ihave ⟨H0, H⟩ := BigSepL.bigSepL_cons.1 $$ H
      iapply BigSepL.bigSepL_cons.2
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      isplitl [H0]
      · iexact H0
      ihave H := ih xs (by simpa using h) $$ H
      iexact H

omit hG in
theorem memberKvRest_first (g : Option GName) (Γ : DistView) :
    kvFloorFresh (GF := GF) g ⊢ |==> memberKvRest g Γ := by
  cases g <;> simp only [kvFloorFresh, memberKvRest]
  · iintro -; imodintro; itrivial
  iintro H
  imod mono_nat_own_update (kvModel Γ.kv []).length (Nat.zero_le _) $$ H with ⟨H, -⟩
  imod monoListLbOwn_nil (GF := GF) (A := EntryModel) Γ.kv.rlog with #HL
  imodintro; iexists []
  iunfold kvfloor.member; iframe H HL

end global

def startAuthLink (au : Bool) (Γ : DistView) (mid : w64) (high : List EntryModel) : IProp GF :=
  bif au then iprop(stableHist (Γ.au mid) Γ.kv ∗ floorStart (Γ.au mid) Γ.kv high) else iprop(True)

def stopAuthLink (au : Bool) (Γ : DistView) (mid : w64) : IProp GF :=
  bif au then iprop(stableHist (Γ.au mid) Γ.kv ∗ floorCrash (Γ.au mid) Γ.kv) else iprop(True)

theorem memberAuthRest_alloc (au : Bool) (Γ : DistView) (mid : w64) :
    memberAuthRest (GF := GF) au Γ mid ⊢ |={⊤}=> ∃ high : List EntryModel,
      monoListLbOwn Γ.kv.rlog high ∗ startAuthLink au Γ mid high ∗ stopAuthLink au Γ mid := by
  cases au <;> simp only [memberAuthRest, startAuthLink, stopAuthLink, Bool.cond_true, Bool.cond_false]
  · iintro -
    imod monoListLbOwn_nil (GF := GF) (A := EntryModel) Γ.kv.rlog with #H
    imodintro; iexists []; iframe H; isplitr <;> itrivial
  iintro ⟨#Hhist, %high, Hf⟩
  imod memberFloor_alloc (Γ.au mid) Γ.kv high $$ Hf with ⟨#Hhigh, Hrun, Hstop⟩
  imodintro; iexists high; iframe Hhist Hhigh Hrun Hstop

theorem memberAuthRest_crash (au : Bool) (Γ : DistView) (mid : w64) :
    stopAuthLink (GF := GF) au Γ mid ∗ crashed ⊢ |={⊤}=> memberAuthRest au Γ mid := by
  cases au <;> simp only [memberAuthRest, stopAuthLink, Bool.cond_true, Bool.cond_false]
  · iintro -; imodintro; itrivial
  iintro ⟨⟨#Hhist, Hstop⟩, #Hcr⟩
  imod memberFloor_crash (Γ.au mid) Γ.kv $$ [Hstop] with H
  · iframe Hstop Hcr
  imodintro; iframe Hhist H

theorem live_of_publish [HasExt idIssueExt] (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF)
    (Γ : DistView) (mid : w64) (high : List EntryModel) (γa : auth.AuthNames)
    (hcg : kvCongr ρ.rd.kv Γ.kv) (hau : ρ.kv.au = true) (hM : E.authMode = .on γa) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ readyPublished E ρ high ∗ floorStart (Γ.au mid) Γ.kv high ∗ notCrashed ⊢
      |={⊤}=> notCrashed ∗ floorLive (Γ.au mid) Γ.kv γa := by
  iintro ⟨#Hrd, #Hpub, Hstart, Hnc⟩
  ihave #Hrd' : isServerReadM true s E ρ.rd $$ []
  · rw [← hau]; iexact Hrd
  ihave ⟨#Hrl, #Hkv, #Htie⟩ := isServerReadM_tie s E ρ.rd $$ Hrd'
  imod kvInvOn_c0 ρ.raft ρ.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imod server.kvInv_startLog ρ.raft ρ.kv $$ Hkv with %hr
  have hr' : ρ.raft.raft.log = Γ.kv.rlog := hr.symm.trans hcg.2.2.2.2.2.2.1
  imod memberFloor_ready (Γ.au mid) Γ.kv E ρ γa hM hau hc hcg hr' high $$ [Hstart Hnc] with ⟨Hnc, #Hlive⟩
  · iframe Hstart Hnc Hrl Htie Hpub
  imodintro; iframe Hnc Hlive

def startLeaseLink (Γ : DistView) (mid : w64) (H : List EntryModel) : IProp GF :=
  if Γ.kv.lm = .none then iprop(True) else
    iprop(leaseview.stable (Γ.ls mid) Γ.kv ∗ leaseview.floorStart (Γ.ls mid) Γ.kv H)

def stopLeaseLink (Γ : DistView) (mid : w64) : IProp GF :=
  if Γ.kv.lm = .none then iprop(True) else
    iprop(leaseview.stable (Γ.ls mid) Γ.kv ∗ leaseview.floorCrash (Γ.ls mid) Γ.kv)

theorem memberLeaseRest_alloc (Γ : DistView) (mid : w64) :
    memberLeaseRest (GF := GF) Γ mid ⊢ |={⊤}=> ∃ H : List EntryModel,
      monoListLbOwn Γ.kv.rlog H ∗ startLeaseLink Γ mid H ∗ stopLeaseLink Γ mid := by
  by_cases hm : Γ.kv.lm = .none <;> simp only [memberLeaseRest, startLeaseLink, stopLeaseLink, hm, ↓reduceIte]
  · iintro -
    imod monoListLbOwn_nil (GF := GF) (A := EntryModel) Γ.kv.rlog with #H
    imodintro; iexists []; iframe H; isplitr <;> itrivial
  iintro ⟨#Hhist, %high, Hf⟩
  imod leaseview.memberFloor_alloc (Γ.ls mid) Γ.kv high $$ Hf with ⟨#Hhigh, Hrun, Hstop⟩
  imodintro; iexists high; iframe Hhist Hhigh Hrun Hstop

theorem memberLeaseRest_crash (Γ : DistView) (mid : w64) :
    stopLeaseLink (GF := GF) Γ mid ∗ crashed ⊢ |={⊤}=> memberLeaseRest Γ mid := by
  by_cases hm : Γ.kv.lm = .none <;> simp only [memberLeaseRest, stopLeaseLink, hm, ↓reduceIte]
  · iintro -; imodintro; itrivial
  iintro ⟨⟨#Hhist, Hstop⟩, #Hcr⟩
  imod leaseview.memberFloor_crash (Γ.ls mid) Γ.kv $$ [Hstop] with H
  · iframe Hstop Hcr
  imodintro; iframe Hhist H

/-- The right to claim the KV floor `g`, found at the log `H`. -/
def startKvLink (g : Option GName) (Γ : DistView) (H : List EntryModel) : IProp GF :=
  match g with
  | none => iprop(True)
  | some γ => kvfloor.floorStart γ Γ.kv H

/-- The generation of the store `E` has claimed the KV floor `g`, found at `H`: a log it has reached is a floor from now
on (`kvfloor.observe`), even before the member is ready. -/
def claimKvLink (g : Option GName) (Γ : DistView) (E : apply.AEnv GF) (H : List EntryModel) : IProp GF :=
  match g with
  | none => iprop(True)
  | some γ => kvfloor.floorClaimed γ Γ.kv H E.γs.slog

instance claimKvLink_persistent (g : Option GName) (Γ : DistView) (E : apply.AEnv GF) (H : List EntryModel) :
    Persistent (claimKvLink g Γ E H) := by unfold claimKvLink; split <;> infer_instance

/-- The right to take the KV floor `g` back after the crash. -/
def stopKvLink (g : Option GName) (Γ : DistView) : IProp GF :=
  match g with
  | none => iprop(True)
  | some γ => kvfloor.floorCrash γ Γ.kv

/-- The generation of the store `E` serves at the KV floor `g`: its reads are at least it (`rangeFloorOk_of_live`). -/
def serveKvLink (g : Option GName) (Γ : DistView) (E : apply.AEnv GF) : IProp GF :=
  match g with
  | none => iprop(True)
  | some γ => kvfloor.floorLive γ Γ.kv E.γs.slog

instance serveKvLink_persistent (g : Option GName) (Γ : DistView) (E : apply.AEnv GF) :
    Persistent (serveKvLink g Γ E) := by unfold serveKvLink; split <;> infer_instance

theorem memberKvRest_alloc (g : Option GName) (Γ : DistView) :
    memberKvRest (GF := GF) g Γ ⊢ |={⊤}=> ∃ H : List EntryModel,
      monoListLbOwn Γ.kv.rlog H ∗ startKvLink g Γ H ∗ stopKvLink g Γ := by
  cases g <;> simp only [memberKvRest, startKvLink, stopKvLink]
  · iintro -
    imod monoListLbOwn_nil (GF := GF) (A := EntryModel) Γ.kv.rlog with #H
    imodintro; iexists []; iframe H; isplitr <;> itrivial
  iintro ⟨%H, Hf⟩
  imod kvfloor.memberFloor_alloc _ Γ.kv H $$ Hf with ⟨#Hhigh, Hrun, Hstop⟩
  imodintro; iexists H; iframe Hhigh Hrun Hstop

theorem memberKvRest_crash (g : Option GName) (Γ : DistView) :
    stopKvLink (GF := GF) g Γ ∗ crashed ⊢ |={⊤}=> memberKvRest g Γ := by
  cases g <;> simp only [memberKvRest, stopKvLink]
  · iintro -; imodintro; itrivial
  exact floor.recover _ _ _

/-- A member that serves at the floor keeps it for `Range` (`client.rangeFloorOk`). -/
theorem rangeFloorOk_of_live (g : Option GName) (Γ : DistView) (E : apply.AEnv GF) :
    serveKvLink g Γ E ⊢ client.rangeFloorOk E (kvFloorSeen g) := by
  unfold client.rangeFloorOk
  cases g <;> simp only [serveKvLink, kvFloorSeen]
  · iintro -
    iintro !> %n Hf
    iexfalso; iexact Hf
  iintro #Hlive !> %n #Hs Hnc
  iunfold srvApi.kvLogLb
  iapply kvfloor.local_floor _ Γ.kv E.γs.slog n ⊤ (fun _ _ => CoPset.mem_full)
  iunfold kvfloor.seen
  iframe Hlive Hnc Hs

/-- What the boot hands to the member's start: each floor's right to begin serving, from a log the publication is
past. -/
def startBoth (au : Bool) (g : Option GName) (Γ : DistView) (mid : w64) (high : List EntryModel) : IProp GF :=
  iprop(∃ Ha Hl Hk : List EntryModel, ⌜Ha <+: high ∧ Hl <+: high ∧ Hk <+: high⌝ ∗
    startAuthLink au Γ mid Ha ∗ startLeaseLink Γ mid Hl ∗ startKvLink g Γ Hk)

/-- What it hands to `Serve` once the member's store `E` exists: `startBoth` with the KV floor claimed. -/
def startClaimed (au : Bool) (g : Option GName) (Γ : DistView) (mid : w64) (high : List EntryModel)
    (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ Ha Hl Hk : List EntryModel, ⌜Ha <+: high ∧ Hl <+: high ∧ Hk <+: high⌝ ∗
    startAuthLink au Γ mid Ha ∗ startLeaseLink Γ mid Hl ∗ claimKvLink g Γ E Hk)

theorem startBoth_claim (au : Bool) (g : Option GName) (Γ : DistView) (mid : w64) (high : List EntryModel)
    (E : apply.AEnv GF) :
    startBoth au g Γ mid high ∗ notCrashed ⊢ |={⊤}=> notCrashed ∗ startClaimed au g Γ mid high E ∗
      ∃ H, claimKvLink g Γ E H := by
  unfold startBoth startClaimed
  iintro ⟨⟨%A, %L, %B, %hp, Ha, Hl, Hk⟩, Hnc⟩
  ihave Hc : iprop(|={⊤}=> notCrashed ∗ claimKvLink g Γ E B) $$ [Hk Hnc]
  · cases g <;> simp only [startKvLink, claimKvLink]
    · imodintro; iframe Hnc
    · iapply floor.claim
      iframe Hk Hnc
  imod Hc with ⟨Hnc, #Hc⟩
  imodintro; iframe Hnc
  isplitl [Ha Hl]
  · iexists A, L, B; iframe Ha Hl Hc; ipureintro; exact hp
  · iexists B; iexact Hc

/-- Two committed logs have a longest. -/
theorem rlog_longest (γ : GName) (A B : List EntryModel) :
    monoListLbOwn (GF := GF) γ A ∗ monoListLbOwn γ B ⊢ ∃ H, monoListLbOwn γ H ∗ ⌜A <+: H ∧ B <+: H⌝ := by
  iintro ⟨#HA, #HB⟩
  ihave %hc := mono_list_lb_valid γ A B $$ HA HB
  rcases hc with h | h
  · iexists B; iframe HB; ipureintro; exact ⟨h, List.prefix_rfl⟩
  · iexists A; iframe HA; ipureintro; exact ⟨List.prefix_rfl, h⟩

theorem memberBoth_alloc (au : Bool) (g : Option GName) (Γ : DistView) (mid : w64) :
    memberAuthRest (GF := GF) au Γ mid ∗ memberLeaseRest Γ mid ∗ memberKvRest g Γ ⊢ |={⊤}=> ∃ high : List EntryModel,
      monoListLbOwn Γ.kv.rlog high ∗ startBoth au g Γ mid high ∗ stopAuthLink au Γ mid ∗ stopLeaseLink Γ mid ∗
        stopKvLink g Γ := by
  iintro ⟨Ha, Hl, Hk⟩
  imod memberAuthRest_alloc au Γ mid $$ Ha with ⟨%A, #HA, Ha, Hsa⟩
  imod memberLeaseRest_alloc Γ mid $$ Hl with ⟨%L, #HL, Hl, Hsl⟩
  imod memberKvRest_alloc g Γ $$ Hk with ⟨%K, #HK, Hk, Hsk⟩
  ihave ⟨%M, #HM, %h1⟩ := rlog_longest Γ.kv.rlog A L $$ [$HA $HL]
  ihave ⟨%H, #HH, %h2⟩ := rlog_longest Γ.kv.rlog M K $$ [$HM $HK]
  imodintro
  iunfold startBoth
  iexists H; iframe HH Hsa Hsl Hsk; iexists A, L, K; iframe Ha Hl Hk
  ipureintro; exact ⟨h1.1.trans h2.1, h1.2.trans h2.1, h2.2⟩

theorem readyPublished_weaken (E : apply.AEnv GF) (ρ : ReqNames) {A H : List EntryModel} (h : A <+: H) :
    readyPublished E ρ H ⊢ readyPublished E ρ A := by
  unfold readyPublished srvReqLogLb
  iintro ⟨%rq, %L, #Hr, #Hp, #H, %hf, #Hb⟩
  iexists rq, L; iframe Hr Hp Hb
  isplitr
  · iapply monoListLbOwn_le _ h $$ H
  ipureintro; exact (opsOf_prefix (h.map EntryModel.toLE)).trans hf

def serveLeaseLink (Γ : DistView) (mid : w64) (E : apply.AEnv GF) : IProp GF :=
  if Γ.kv.lm = .none then iprop(True) else
    iprop(leaseview.stable (Γ.ls mid) Γ.kv ∗
      leaseview.floorLive (Γ.ls mid) Γ.kv (mvcc.api.mvccLeases E.γ) ∗
      ⌜Γ.kv.lm = .revocable → E.lpRow ≠ none⌝)

def serveLink (au : Bool) (g : Option GName) (Γ : DistView) (mid : w64) (E : apply.AEnv GF) : IProp GF :=
  iprop((bif au then serveAuthLink Γ mid E else iprop(True)) ∗ serveLeaseLink Γ mid E ∗ serveKvLink g Γ E)

instance serveLeaseLink_persistent (Γ : DistView) (mid : w64) (E : apply.AEnv GF) :
    Persistent (serveLeaseLink Γ mid E) := by unfold serveLeaseLink; split <;> infer_instance

instance serveLink_persistent (au : Bool) (g : Option GName) (Γ : DistView) (mid : w64) (E : apply.AEnv GF) :
    Persistent (serveLink au g Γ mid E) := by cases au <;> simp only [serveLink, Bool.cond_true, Bool.cond_false] <;> infer_instance

theorem leaseReadFacts [HasExt idIssueExt] (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) :
    isServerReadM ρ.kv.au s E ρ.rd ⊢
      srvRaftLogInv ρ.raft ∗ kvInv ρ.raft ρ.kv ∗ ⌜ρ.kv.lm = E.lm⌝ := by
  unfold isServerReadM srvReadFieldsAtM
  iintro ⟨%v, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkvi, -⟩
  ihave #Hkvi := srvKVInvsM_true s E ρ.rd $$ Hkvi
  iunfold srvKVInvs at Hkvi
  icases Hkvi with ⟨#Hkv, -, #Hrl, -, -, -, -, %Hrows, -⟩
  isplitl []
  · iexact Hrl
  isplitl []
  · iexact Hkv
  ipureintro; exact Hrows.1

/-- Requested-log positions count non-filler entries of the physical
log. The comparison survives a new generation with different fillers. -/
theorem requestedLength (γ : ServerRaftNames) (A L : List EntryModel) (he : srvEqv γ A L) :
    srvRaftLogInv (GF := GF) γ ∗ srvReqLogLb γ L ⊢ |={⊤}=>
      ⌜L.length = (opsOf (A.map EntryModel.toLE)).length⌝ := by
  unfold srvRaftLogInv srvReqLogLb
  iintro ⟨⟨#Hi,-⟩,#HL⟩
  iunfold srvLogInv at Hi
  iinv Hi with ⟨%Lf, %P, %F, %R, >Hcore, Hregs⟩ Hclose
  iunfold srvLogCore at Hcore
  icases Hcore with ⟨Hown, Hlog, HP, HF, HR, Hfr, %Hfacts⟩
  ihave %hp := mono_list_auth_lb_valid γ.raft.log _ Lf L $$ Hlog HL
  imod Hclose $$ [Hown Hlog HP HF HR Hfr Hregs] with -
  · inext; iexists Lf, P, F, R
    iunfold srvLogCore; iframe Hown Hlog HP HF HR Hfr Hregs
    ipureintro; exact Hfacts
  imodintro; ipureintro
  rw [he.2.2, opsOf_nofill, List.length_map]
  intro e h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  exact Hfacts.2.1 m (hp.2.subset hm)

theorem published_mark (E : apply.AEnv GF) (r : ReadNames) (k : KVNames)
    (A L : List EntryModel) (he : srvEqv r.raft A L) (hlg : E.lg = true)
    (ht : k.lm = .revocable → E.lpRow ≠ none) :
    srvRaftLogInv (GF := GF) r.raft ∗ srvReqLogLb r.raft L ∗ leasePublished E (kvLeases k L) A ⊢
      |={⊤}=> ∃ j, lease.leaseIdsAt (mvcc.api.mvccLeases E.γ) j (kvLeases k L).ids ∗
        leaseview.markedAt (mvcc.api.mvccLeases E.γ) k j L.length := by
  simp only [leasePublished, hlg, ite_true]
  iintro ⟨#Hrl,#HL,%j,#Hids,#Htag⟩
  imod requestedLength _ _ _ he $$ [$Hrl $HL] with %hlen
  imodintro; iexists j; iframe Hids
  iunfold leaseview.markedAt
  split
  · rename_i hm
    ihave #Htag := Htag $$ %(Or.inl (ht hm))
    iexists A; iframe Htag; ipureintro; exact Nat.le_of_eq hlen
  · itrivial

theorem lease_live_of_publish [HasExt idIssueExt] (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF)
    (Γ : DistView) (mid : w64) (H : List EntryModel) (hcg : kvCongr ρ.rd.kv Γ.kv) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ readyPublished E ρ H ∗ startLeaseLink Γ mid H ∗
      server.memberLeaseReady s E ρ.rd Γ.kv.lm ∗ notCrashed ⊢
      |={⊤}=> notCrashed ∗ serveLeaseLink Γ mid E := by
  unfold startLeaseLink serveLeaseLink
  by_cases hm : Γ.kv.lm = .none <;> simp only [hm, ↓reduceIte]
  · iintro ⟨-, -, -, -, Hnc⟩; imodintro; iframe Hnc
  iintro ⟨#Hrd, #Hpub, ⟨#Hs, Hstart⟩, #Hlr, Hnc⟩
  ihave %hrow : ⌜Γ.kv.lm = .revocable → E.lpRow ≠ none⌝ $$ []
  · iunfold server.memberLeaseReady at Hlr
    split
    · icases Hlr with ⟨-,Htag⟩
      iunfold server.memberTag at Htag
      icases Htag with ⟨%h,-⟩; ipureintro; exact fun _ => h.1
    · rename_i hn; ipureintro; exact fun h => (hn h).elim
  ihave ⟨#Hrl, #Hkv, %hrows⟩ := leaseReadFacts s E ρ $$ Hrd
  have heq : ρ.kv.lm = Γ.kv.lm := hcg.2.2.2.2.2.2.2.2.1
  have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [← hrows, heq]; exact hm)
  imod kvInvOn_c0 ρ.raft ρ.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imod server.kvInv_startLog ρ.raft ρ.kv $$ Hkv with %hr
  have hr' : ρ.raft.raft.log = Γ.kv.rlog := hr.symm.trans hcg.2.2.2.2.2.2.1
  imod readyPublished_lease E ρ H hc $$ [$Hrl $Hkv $Hpub] with ⟨%P, %hp, #HP, %A, %he, #Hids⟩
  have hv : leaseview.validLog Γ.kv P := by
    rw [heq] at hp
    exact ⟨fun h => h ▸ hp.2.1, hp.2.2⟩
  have hle : kvLeases ρ.kv P = kvLeases Γ.kv P := kvLeases_kvCongr hcg P
  rw [hle]
  imod published_mark E ρ.rd Γ.kv A P he hlg hrow $$ [$Hrl $HP $Hids] with ⟨%j, #Hids, #Htag⟩
  iunfold srvReqLogLb at HP
  rw [hr']
  imod leaseview.memberFloor_start (Γ.ls mid) Γ.kv H (mvcc.api.mvccLeases E.γ) $$ [Hstart Hnc] with ⟨Hnc, #Hlive⟩
  · iframe Hstart Hnc
    iunfold leaseview.covers
    iexists P, j; iframe HP Hids Htag
    ipureintro; exact ⟨hp.1, hv⟩
  imodintro; iframe Hnc Hs Hlive; ipureintro; exact hrow

/-- The publication puts the serving store past the KV floor's log. -/
theorem kv_live_of_publish [HasExt idIssueExt] (s : Loc) (ρ : ReqNames) (E : apply.AEnv GF)
    (g : Option GName) (Γ : DistView) (H : List EntryModel) (hcg : kvCongr ρ.rd.kv Γ.kv) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ readyPublished E ρ H ∗ claimKvLink g Γ E H ⊢
      |={⊤}=> serveKvLink g Γ E := by
  cases g <;> simp only [claimKvLink, serveKvLink]
  · iintro -; imodintro; itrivial
  iintro ⟨#Hrd, #Hpub, #Hclaim⟩
  ihave ⟨#Hrl, #Hkv, -⟩ := leaseReadFacts s E ρ $$ Hrd
  imod kvInvOn_c0 ρ.raft ρ.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imod readyPublished_kv E ρ H hc $$ [$Hrl $Hpub] with ⟨%L, %hp, -, #HL⟩
  have hle : kvModel ρ.kv L = kvModel Γ.kv L := kvModel_kvCongr hcg L
  rw [hle]
  imodintro
  iapply floor.serve
  iframe Hclaim
  iunfold kvfloor.covers
  iunfold srvApi.kvLogLb at HL
  iapply monoListLbOwn_le _ (kvModel_prefix Γ.kv H L hp) $$ HL

theorem needPub_false {lm : lease.Mode} {g : Option GName} (h : server.needPub lm g = false) : g = none ∧ lm = .none := by
  unfold server.needPub at h
  rw [Bool.or_eq_false_iff] at h
  refine ⟨?_, by simpa using h.2⟩
  cases g
  · rfl
  · exact absurd h.1 (by simp)

set_option maxHeartbeats 850000 in
/-- ReadyNotify carries a publication past every generation's high-water
mark. Link the current store to the stable publication authority before Serve. -/
theorem memberUpAt_ready [HasExt idIssueExt]
    (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (lm : lease.Mode) (γl : GName) (g : Option GName) (Γ : DistView) (high : List EntryModel)
    (hcg : kvCongr ρ.rd.kv Γ.kv) (hlm : Γ.kv.lm = lm)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (wt : Bool) :
    server.memberUpAt au K s ρ E₀ lg γn mid lm γl true high (df := df) (pub := server.needPub lm g) (wt := wt) ∗ startClaimed au g Γ mid high E₀ ∗ notCrashed ⊢
      |={⊤}=> notCrashed ∗ server.memberUpAt au K s ρ E₀ lg γn mid lm γl true [] (serveLink au g Γ mid) df
        (server.needPub lm g) wt := by
  iintro ⟨Hup, Hstart, Hnc⟩
  by_cases hq : au = false ∧ server.needPub lm g = false
  · -- the boot keeps nothing past a crash
    obtain ⟨rfl, hq⟩ := hq
    imodintro; iframe Hnc
    simp only [server.memberUpAt, hq, Bool.cond_false]; iexact Hup
  iunfold startClaimed at Hstart
  icases Hstart with ⟨%A, %L, %B, %hp, Ha, Hl, Hk⟩
  iunfold server.memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, Hcca⟩
  have hau := HE.2.1
  obtain ⟨γa, hM⟩ := HE.2.2.1
  simp only [Bool.cond_true]
  ihave ⟨Hauth, #Hpub⟩ : iprop((bif au then iprop(srvAuthLb s E ∗ srvAuthStoreOn s E.authMode E.RD ∗ server.memberRegistry E ρ.rd.raft ∗
      srvRootAuthAt s E.authMode) else srvAuthLb s E) ∗ readyPublished E ρ high) $$ [Hauth]
  · cases au <;> simp only [Bool.cond_true, Bool.cond_false]
    · have hp : server.needPub lm g = true := by
        cases h : server.needPub lm g
        · exact (hq ⟨rfl, h⟩).elim
        · rfl
      rw [hp, Bool.cond_true]
      icases Hauth with ⟨H1, H2⟩; iframe H1 H2
    · icases Hauth with ⟨H1, H2, H3, H4, H5⟩; iframe H1 H2 H3 H4 H5
  ihave #Hpl := readyPublished_weaken E ρ hp.2.1 $$ Hpub
  ihave #Hpk := readyPublished_weaken E ρ hp.2.2 $$ Hpub
  ihave #Hlr : server.memberLeaseReady s E ρ.rd Γ.kv.lm $$ []
  · rw [hlm]; iexact Hlrd
  imod lease_live_of_publish s ρ E Γ mid L hcg $$ [$Hrd $Hpl $Hl $Hlr $Hnc] with ⟨Hnc, #Hlease⟩
  ihave Hk : claimKvLink g Γ E B $$ [Hk]
  · have he : E.γs = E₀.γs := HE.1.1
    unfold claimKvLink; rw [he]; iexact Hk
  imod kv_live_of_publish s ρ E g Γ B hcg $$ [$Hrd $Hpk $Hk] with #Hkvl
  ihave Hal : iprop(|={⊤}=> notCrashed ∗ (bif au then serveAuthLink Γ mid E else iprop(True))) $$ [Ha Hnc]
  · cases au <;> simp only [startAuthLink, Bool.cond_true, Bool.cond_false]
    · imodintro; iframe Hnc
    icases Ha with ⟨#Hstable, Ha⟩
    ihave #Hpa := readyPublished_weaken E ρ hp.1 $$ Hpub
    imod live_of_publish s ρ E Γ mid A γa hcg hau hM $$ [$Hrd $Hpa $Ha $Hnc] with ⟨Hnc, #Hlive⟩
    imodintro; iframe Hnc
    iunfold serveAuthLink; iexists γa; iframe Hstable Hlive; ipureintro; exact hM
  imod Hal with ⟨Hnc, Hal⟩
  imodintro; iframe Hnc
  iunfold server.memberUpAt
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  simp only [Bool.cond_true]
  iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
  iunfold serveLink
  cases au <;> simp only [Bool.cond_true, Bool.cond_false]
  · have hp : server.needPub lm g = true := by
      cases h : server.needPub lm g
      · exact (hq ⟨rfl, h⟩).elim
      · rfl
    rw [hp, Bool.cond_true]
    iframe Hauth Hlease Hkvl
  · icases Hauth with ⟨H1, H2, H3, H4⟩
    iframe H1 H2 H3 H4 Hal Hlease Hkvl
