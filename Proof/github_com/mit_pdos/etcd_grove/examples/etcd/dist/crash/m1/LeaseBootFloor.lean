/- Both stable views use the same requested log. Publish once past both bounds. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthFloorLink
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseMemberFloor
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

def startBoth (au : Bool) (Γ : DistView) (mid : w64) (high : List EntryModel) : IProp GF :=
  iprop(∃ Ha Hl : List EntryModel, ⌜Ha <+: high ∧ Hl <+: high⌝ ∗
    startAuthLink au Γ mid Ha ∗ startLeaseLink Γ mid Hl)

theorem memberBoth_alloc (au : Bool) (Γ : DistView) (mid : w64) :
    memberAuthRest (GF := GF) au Γ mid ∗ memberLeaseRest Γ mid ⊢ |={⊤}=> ∃ high : List EntryModel,
      monoListLbOwn Γ.kv.rlog high ∗ startBoth au Γ mid high ∗ stopAuthLink au Γ mid ∗ stopLeaseLink Γ mid := by
  iintro ⟨Ha, Hl⟩
  imod memberAuthRest_alloc au Γ mid $$ Ha with ⟨%A, #HA, Ha, Hsa⟩
  imod memberLeaseRest_alloc Γ mid $$ Hl with ⟨%L, #HL, Hl, Hsl⟩
  ihave %hc := mono_list_lb_valid Γ.kv.rlog A L $$ HA HL
  imodintro
  iunfold startBoth
  rcases hc with h | h
  · iexists L; iframe HL Hsa Hsl; iexists A, L; iframe Ha Hl
    ipureintro; exact ⟨h, List.prefix_rfl⟩
  iexists A; iframe HA Hsa Hsl; iexists A, L; iframe Ha Hl
  ipureintro; exact ⟨List.prefix_rfl, h⟩

theorem readyPublished_weaken (E : apply.AEnv GF) (ρ : ReqNames) {A H : List EntryModel} (h : A <+: H) :
    readyPublished E ρ H ⊢ readyPublished E ρ A := by
  unfold readyPublished srvReqLogLb
  iintro ⟨%rq, %L, #Hr, #Hp, #H, %hf⟩
  iexists rq, L; iframe Hr Hp
  isplitr
  · iapply monoListLbOwn_le _ h $$ H
  ipureintro; exact (opsOf_prefix (h.map EntryModel.toLE)).trans hf

def serveLeaseLink (Γ : DistView) (mid : w64) (E : apply.AEnv GF) : IProp GF :=
  if Γ.kv.lm = .none then iprop(True) else
    iprop(leaseview.stable (Γ.ls mid) Γ.kv ∗
      leaseview.floorLive (Γ.ls mid) Γ.kv (mvcc.api.mvccLeases E.γ) ∗
      ⌜Γ.kv.lm = .revocable → E.lpRow ≠ none⌝)

def serveLink (au : Bool) (Γ : DistView) (mid : w64) (E : apply.AEnv GF) : IProp GF :=
  iprop((bif au then serveAuthLink Γ mid E else iprop(True)) ∗ serveLeaseLink Γ mid E)

instance serveLeaseLink_persistent (Γ : DistView) (mid : w64) (E : apply.AEnv GF) :
    Persistent (serveLeaseLink Γ mid E) := by unfold serveLeaseLink; split <;> infer_instance

instance serveLink_persistent (au : Bool) (Γ : DistView) (mid : w64) (E : apply.AEnv GF) :
    Persistent (serveLink au Γ mid E) := by cases au <;> simp only [serveLink, Bool.cond_true, Bool.cond_false] <;> infer_instance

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

set_option maxHeartbeats 850000 in
/-- ReadyNotify carries a publication past every generation's high-water
mark. Link the current store to the stable publication authority before Serve. -/
theorem memberUpAt_ready [HasExt idIssueExt]
    (au K : Bool) (s : Loc) (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF)
    (mid : w64) (lm : lease.Mode) (γl : GName) (Γ : DistView) (high : List EntryModel)
    (hcg : kvCongr ρ.rd.kv Γ.kv) (hlm : Γ.kv.lm = lm)
    (df : Option (Loc → apply.AEnv GF → IProp GF) := none) (wt : Bool := true) :
    server.memberUpAt au K s ρ E₀ lg γn mid lm γl true high (df := df) (wt := wt) ∗ startBoth au Γ mid high ∗ notCrashed ⊢
      |={⊤}=> notCrashed ∗ server.memberUpAt au K s ρ E₀ lg γn mid lm γl true [] (serveLink au Γ mid) df wt := by
  cases au
  · by_cases hm : lm = .none
    · iintro ⟨Hup, -, Hnc⟩; imodintro; iframe Hnc
      simp only [server.memberUpAt, Bool.cond_false, hm, ↓reduceIte]; iexact Hup
    iintro ⟨Hup, Hstart, Hnc⟩
    iunfold startBoth at Hstart
    icases Hstart with ⟨%A, %L, %hp, -, Hl⟩
    iunfold server.memberUpAt at Hup
    icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
      Hright, Hcca⟩
    simp only [Bool.cond_false, Bool.cond_true, hm, ↓reduceIte]
    icases Hauth with ⟨#Hlb, #Hpub⟩
    ihave #Hp := readyPublished_weaken E ρ hp.2 $$ Hpub
    ihave #Hlr : server.memberLeaseReady s E ρ.rd Γ.kv.lm $$ []
    · rw [hlm]; iexact Hlrd
    imod lease_live_of_publish s ρ E Γ mid L hcg $$ [$Hrd $Hp $Hl $Hlr $Hnc] with ⟨Hnc, #Hlease⟩
    ihave #Hlink : serveLink false Γ mid E $$ []
    · simp only [serveLink, Bool.cond_false]; iframe Hlease
    imodintro; iframe Hnc
    iunfold server.memberUpAt
    iexists E, cfg, γw
    isplitr
    · ipureintro; exact HE
    simp only [Bool.cond_false, Bool.cond_true, hm, ↓reduceIte]
    iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hlb Hlink Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
  iintro ⟨Hup, Hstart, Hnc⟩
  iunfold startBoth at Hstart
  icases Hstart with ⟨%A, %L, %hp, Hstart, Hl⟩
  iunfold startAuthLink at Hstart
  iunfold server.memberUpAt at Hup
  icases Hup with ⟨%E, %cfg, %γw, %HE, #Hpool, #Hvp, #Hrs, #Hcvo, #Hreq, #Hrd, Hauth, Hgo, Hlg, Hrr, Hwb, Hsf, Hbemu, Hpc, #Hlrd,
    Hright, Hcca⟩
  simp only [Bool.cond_true]
  icases Hstart with ⟨#Hstable, Hstart⟩
  icases Hauth with ⟨#Hlb, #Hstore, #Hreg, #Hpub⟩
  have hau := HE.2.1
  obtain ⟨γa, hM⟩ := HE.2.2.1
  ihave #Hpa := readyPublished_weaken E ρ hp.1 $$ Hpub
  ihave #Hpl := readyPublished_weaken E ρ hp.2 $$ Hpub
  ihave #Hlr : server.memberLeaseReady s E ρ.rd Γ.kv.lm $$ []
  · rw [hlm]; iexact Hlrd
  imod lease_live_of_publish s ρ E Γ mid L hcg $$ [$Hrd $Hpl $Hl $Hlr $Hnc] with ⟨Hnc, #Hlease⟩
  imod live_of_publish s ρ E Γ mid A γa hcg hau hM $$ [$Hrd $Hpa $Hstart $Hnc] with ⟨Hnc, #Hlive⟩
  ihave #Hlink : serveLink true Γ mid E $$ []
  · simp only [serveLink, Bool.cond_true]; iframe Hlease
    iunfold serveAuthLink; iexists γa; iframe Hstable Hlive; ipureintro; exact hM
  imodintro; iframe Hnc
  iunfold server.memberUpAt
  iexists E, cfg, γw
  isplitr
  · ipureintro; exact HE
  simp only [Bool.cond_true]
  iframe Hpool Hvp Hrs Hcvo Hreq Hrd Hlb Hstore Hreg Hlink Hgo Hlg Hrr Hwb Hsf Hbemu Hpc Hlrd Hright Hcca
