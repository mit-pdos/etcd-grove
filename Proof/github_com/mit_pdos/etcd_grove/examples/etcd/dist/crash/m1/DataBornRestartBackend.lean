/- Lean-first (no Rocq counterpart).

**The born data store's restart backend helpers and laws** (I-B, I-S, I-F, I-W; W06 C2/3 data side,
2026-12-13; codex-1 #92 7679359049).

Defs tier (imports no proof/linking modules):
* `bornRestartEntry`: opens `dataStoreB` at `BornPh.rest none none` with `bootClosed g.γb` (`3 ≤ n`),
  giving `d.db = some D0`, calling `restCB_facts` BEFORE `restCB_lend` for `dbCertS c.γ d.prov D0`,
  reading `optLb WLb d.prov` from `dataRepB`, and lending the `db` claim at `BornPh.rest (some (js, hs, hs)) none`.
* `dbCertS_to_restartTmp` and `dbCertS_restartImgFacts`: from `dbCertS c.γ prov D`, `kvPin`,
  `srvRaftLogInv`, and `kvInv`, derives `D ≠ ∅` (works even at index 0, via `walkR.on_present` on `"members"`),
  `metaIs D (metaIdx D, metaTermOf D)`, `RestartTmp.dbCert`, and every pure and spatial image fact
  required by `dataR.bootstrapBackend.spec` (`Ops.lean:395-414`) — uniformly for `D0` (kept arm) and `Dj` (recovery arm).
* `bornRun_tkSaved`: at `BornPh.run u r` with `u < uint.nat j`, resolves `SDK srvSnapSd ∨ snapSaved`
  to `snapSaved` (contradicting the floor lower bound against `floorCeilB γf γc u` with 0 credits).
* `bornRestartTake`: on the recovery arm (`uint.nat (metaIdx D0) < uint.nat p.1`), runs
  `bornROpen_runName_closed` + `bornRun_tkSaved` + `bornTakeAtCeiling` to take `p.1` from `snapDirInvH`
  and obtain `Dj`, `snapHeldQ`, `imgPinB`, `□ img L p.1 Dj`, and `BornPh.running (some p.1) none u r`.
* Named sub-premises for the remaining open tracks (clearly separated, never hidden):
  - `bornRestartBootOpenLaw`: `bootOpenLawR` at `Pr = True, Hk = True` for `openSeedMd` (same open track as W02's `hCert`).
  - `bornRestartRecoverLaw`: recovery rename + reopen + provenance step from `bornRestartTake`'s
    taken snapshot (`BornPh.running (some p.1)`, `snapHeldQ`, `□ img L p.1 Dj`, `bPathQ`) to
    `bkRecPartsQ` + `RecPost` (isolates rename provenance `□ WLb (uint.nat p.1)` + `bornMember` + `BornPh` rename). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpenGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSync
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTake
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornInstall
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootRestartWalk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootOpenLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartImg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootClusterImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/-! ### Part 1: Image facts from `dbCertS` (uniform for kept `D0` and recovered `Dj`) -/

section imgFacts
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `srvRLogLb` depends only on `γ.cl` (independent of `γ.reg`). -/
theorem srvRLogLb_congr_cl (γ1 γ2 : SrvRaft) (hcl : γ1.cl = γ2.cl) (A : List EntryModel) :
    srvRLogLb (GF := GF) ⟨γ1, [], W64 0⟩ A ⊢ srvRLogLb ⟨γ2, [], W64 0⟩ A := by
  unfold srvRLogLb
  rw [hcl]
  exact .rfl

/-- `srvImageOn` depends only on `γ.cl`, `γ.boot`, `γ.mt` (independent of `γ.reg`). -/
theorem srvImageOn_congr (γ1 γ2 : SrvRaft)
    (hcl : γ1.cl = γ2.cl) (hboot : γ1.boot = γ2.boot) (hmt : γ1.mt = γ2.mt)
    (i : w64) (D : backend.Data) :
    srvImageOn (GF := GF) γ1 i D ⊢ srvImageOn γ2 i D := by
  unfold srvImageOn dbImageOn
  iintro ⟨⟨%γk, %hk, %A, %u, #Hl, %hf, #Hm⟩, #Hp⟩
  isplitr
  · iexists γk
    isplitr
    · ipureintro; rw [← hmt]; exact hk
    iexists A, u
    isplitr
    · iapply srvRLogLb_congr_cl γ1 γ2 hcl A $$ Hl
    isplitr
    · ipureintro; rw [← hboot]; exact hf
    iexact Hm
  · rw [← hcl]; iexact Hp

/-- Convert `Skel.dbCertS` at `γ0` to `RestartTmp.dbCert` at any `γ` with the same `cl`, `boot`, `mt`. -/
theorem dbCertS_to_restartTmp (γ0 γ : SrvRaft)
    (hcl : γ0.cl = γ.cl) (hboot : γ0.boot = γ.boot) (hmt : γ0.mt = γ.mt)
    (r : Option Nat) (D : backend.Data) :
    dbCertS (GF := GF) γ0 r D ⊢ RestartTmp.dbCert γ r D := by
  unfold dbCertS RestartTmp.dbCert dsRt RestartTmp.dsRt
  iintro ⟨#Hi, #Hconf, #Hrt⟩
  isplitr
  · iapply srvImageOn_congr γ0 γ hcl hboot hmt (metaIdx D) D $$ Hi
  rw [hcl]
  iframe Hconf Hrt

/-- `imageRestAtOn` implies `metaIs D (i, metaTermOf D)`. -/
theorem imageRestAtOn_metaIs {γk : KVNames} {bootLog : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (h : imageRestAtOn γk bootLog i L A D) :
    metaIs D (i, metaTermOf D) := by
  obtain ⟨hci, ⟨t, ht⟩, -⟩ := h
  have hm : metaIs D (i, t) := ⟨hci, ht⟩
  rw [metaTermOf_of_metaIs hm]
  exact hm

/-- `imageRestAtOn` implies `D ≠ ∅` (the `"members"` bucket is present, even at index 0). -/
theorem imageRestAtOn_ne_empty {γk : KVNames} {bootLog : List EntryM} {i : w64} {L A : List EntryModel}
    {D : backend.Data} (h : imageRestAtOn γk bootLog i L A D) : D ≠ ∅ := by
  intro h0
  have hp := walkR.on_present h go!"members" (by simp [mvcc.restBuckets])
    (by unfold auth.authBkts; decide) (by simp [restBoot, restBootBk])
  rw [h0] at hp
  exact hp (GMap.lookup_empty go!"members")

/-- `srvImageOn` directly supplies `metaIs D (j, metaTermOf D)` and `(j = 0 ∨ srvCIPair)`. -/
theorem srvImageOn_meta_ci (γ : SrvRaft) (j : w64) (D : backend.Data) :
    srvImageOn (GF := GF) γ j D ⊢
      ⌜metaIs D (j, metaTermOf D)⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf D)) := by
  unfold srvImageOn dbImageOn
  iintro ⟨⟨%γk, -, %A, %u, -, %hf, -⟩, #Hp⟩
  isplitr
  · ipureintro; exact imageRestAtOn_metaIs hf.2.1
  · icases Hp with (%h0 | #Hc)
    · ileft; ipureintro; exact h0
    · iright; iintro !>; iexact Hc

/-- Pure and spatial image facts of `dataR.bootstrapBackend.spec` (`Ops.lean:395-414`), plus
`D ≠ ∅` and `metaIs D (metaIdx D, metaTermOf D)`, derived uniformly from `dbCertS`, `kvPin`,
`srvRaftLogInv`, and `kvInv`. -/
theorem dbCertS_restartImgFacts (γ0 γ : SrvRaft) (ρo : ReqNames)
    (hcl : γ0.cl = γ.cl) (hboot : γ0.boot = γ.boot) (hmt : γ0.mt = γ.mt)
    (hPin : RestartTmp.kvPin γ ρo.rd.kv) (r : Option Nat) (D : backend.Data) :
    ⊢ srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ -∗
      kvInv (GF := GF) ⟨γ, [], W64 0⟩ ρo.rd.kv -∗
      dbCertS (GF := GF) γ0 r D ={⊤}=∗
      □ RestartTmp.dbCert γ r D ∗
      ∃ (A : List EntryModel) (u : Bool),
        ⌜D ≠ ∅ ∧ metaIs D (metaIdx D, metaTermOf D) ∧
          uint.nat (metaIdx D) = A.length ∧
          imageRestAtOn ρo.rd.kv γ.boot (metaIdx D) A A D ∧
          imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) ∧
          claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧
          (∀ f, ((restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx D)) γ.boot.length) A).mem.lookup f).map
              apply.MemberM.peerURLs =
            ((memBoot (γ.boot.take (min (uint.nat (metaIdx D)) γ.boot.length))).lookup f).map
              apply.MemberM.peerURLs) ∧
          membership.allVoters (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx D)) γ.boot.length) A).mem ∧
          clusterVerLogOk A ∧
          membership.clusterImageOk (restModel (W64 0) γ.boot A).bk
            (restModelAt (W64 0) γ.boot (min (uint.nat (metaIdx D)) γ.boot.length) A).mem ∧
          (∀ f, ((restModel (W64 0) γ.boot A).mem.lookup f).map apply.MemberM.peerURLs =
            ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs)⌝ ∗
        srvRLogLb ⟨γ, [], W64 0⟩ A ∗
        mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u ∗
        (⌜metaIdx D = W64 0⌝ ∨ srvCIPair γ.cl (metaIdx D) (metaTermOf D)) ∗
        (∃ mb : Membership, confAt γ.cl (uint.nat (metaIdx D)) mb ∗ confRowW γ.cl (metaIdx D) D mb) := by
  iintro #Hsrl #Hkv #Hcert
  ihave #Hdb : RestartTmp.dbCert γ r D $$ []
  · iapply dbCertS_to_restartTmp γ0 γ hcl hboot hmt r D $$ Hcert
  ihave #Hdb' := Hdb
  iunfold RestartTmp.dbCert at Hdb'
  icases Hdb' with ⟨#Himg, #Hconf, -⟩
  have hPin' : kvPin γ ρo.rd.kv := hPin
  icases srvImageOn_at γ ρo.rd.kv hPin' (metaIdx D) D $$ Himg with ⟨%A, %u, #HLb, %hImg, #Hmv, #Hpair⟩
  obtain ⟨hZ, hRest, hSt, hClm⟩ := hImg
  have hLen : uint.nat (metaIdx D) = A.length := by
    have := uint_nat_eq (metaIdx D); omega
  have hNe : D ≠ ∅ := imageRestAtOn_ne_empty hRest
  have hMeta : metaIs D (metaIdx D, metaTermOf D) := imageRestAtOn_metaIs hRest
  imod restart_clusterVerLogOk ⟨γ, [], W64 0⟩ ρo.rd.kv A rfl $$ Hkv Hsrl HLb with %hCvl
  simp only [List.nil_append] at hCvl
  imod restart_peerURLs ⟨γ, [], W64 0⟩ ρo.rd.kv A rfl $$ Hkv Hsrl HLb with %hPurl
  imod restart_voters ⟨γ, [], W64 0⟩ ρo.rd.kv A rfl $$ Hkv Hsrl HLb with %hVot
  imod restart_clusterImageOk ⟨γ, [], W64 0⟩ A rfl hCvl $$ [$Hsrl $HLb] with %hCio
  -- Prefix vs full boot log for `restModelAt ... (min A.length γ.boot.length) A`
  ihave #Hsrl' := Hsrl
  iunfold srvRaftLogInv at Hsrl'
  icases Hsrl' with ⟨-, #Hcl, -, -, -, #Hb, %Hvs0⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix ⟨γ, [], W64 0⟩ _ A $$ [$Hb $HLb]
  have hAt : (∀ f, ((restModelAt (W64 0) γ.boot (min A.length γ.boot.length) A).mem.lookup f).map
      apply.MemberM.peerURLs =
      ((memBoot (γ.boot.take (min A.length γ.boot.length))).lookup f).map apply.MemberM.peerURLs) ∧
      membership.allVoters (restModelAt (W64 0) γ.boot (min A.length γ.boot.length) A).mem := by
    rcases Nat.lt_or_ge A.length γ.boot.length with hlt | hge
    · have hmin : min A.length γ.boot.length = A.length := Nat.min_eq_left (by omega)
      rw [hmin]
      have hAp : A <+: γ.boot.map EntryModel.ofM := by
        rcases Hpfx with h | h
        · have hl := h.length_le; simp only [List.length_map] at hl; omega
        · exact h
      have hAe : A = (γ.boot.take A.length).map EntryModel.ofM := by
        have h1 := List.prefix_iff_eq_take.1 hAp
        rw [List.map_take]; exact h1
      have hmem : (restModelAt (W64 0) γ.boot A.length A).mem = memBoot (γ.boot.take A.length) := by
        generalize A.length = k at hAe
        rw [hAe]
        have h := restModelAt_window γ.vs γ.boot k k Hvs0.2.2.1 Hvs0.2.1 Hurl
          (fun e he cc hd => Hbcc0 e he cc hd)
        simpa only [Nat.max_self] using h
      rw [hmem]
      refine ⟨fun _ => rfl, ?_⟩
      have hmv := (memVoters_restModel γ.vs (W64 0) (γ.boot.take A.length) []
        (fun e he cc hd => Hbcc0 e (List.mem_of_mem_take he) cc hd) (fun _ h => nomatch h)).1
      intro k mm hk
      exact (hmv k mm (by simpa [restModel, restBoot] using hk)).2.2
    · have hmin : min A.length γ.boot.length = γ.boot.length := Nat.min_eq_right hge
      rw [hmin, restModelAt_full _ _ _ _ (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
      exact ⟨hPurl, hVot⟩
  imodintro
  iframe Hdb
  iexists A, u
  iframe HLb Hmv Hpair Hconf
  ipureintro
  rw [hLen]
  exact ⟨hNe, hMeta, rfl, hRest, hSt, hClm, hAt.1, hAt.2, hCvl, hCio, hPurl⟩

/-- Return the actual lower bound from the cap update to the backend sync. -/
theorem kbStageB_syncCap (c : DataNU) (γf γb : GName) (r : Option Nat) :
    ⊢ backend.kbSyncI (GF := GF) (kbStageB c γf γb r) (fun D => monoNatLbOwn γf (uint.nat (metaIdx D))) := by
  iunfold backend.kbSyncI
  iintro !> %Dl %Dn HK
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, %hpre, Hf⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hI, -, #Hn, -⟩
  imod (mono_nat_own_update (GF := GF) (γ := γf) (uint.nat (metaIdx Dn)) hI.2.2) $$ Hf with ⟨Hf, #Hlb⟩
  imodintro
  isplitl
  · iunfold kbStageB
    iexists n
    iframe Ha
    isplitr [Hf]
    · iunfold dsKBP
      iexists C
      iframe Hc
      isplitr; · ipureintro; exact ⟨hI.2.1, hI.2.1, Nat.le_refl _⟩
      isplitl; iexact Hn; isplitl; iexact Hn
      iintro %h; exact absurd rfl h
    · isplitr; · ipureintro; exact fun h => ⟨(hpre h).2, (hpre h).2⟩
      iexact Hf
  · iintro !>; iexact Hlb

/-- Sync-dir frame law for `openSeedMd` (matching `DataBornBackend.syncFrames`). -/
theorem bornRestart_syncFrames [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
    [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (γc γb : GName) (r : Option Nat) (gic gout γo : GName) (J : Ino) (A : IProp GF)
    (hfs : ∃ cf, theFs GF = some cf) :
    ⊢ bootSyncLaw (openSeedMd c γc γb r (kbStageIC c γb) (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γo)
      (fun y => iprop(A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare y.2 J)))
      (fun y => iprop(A ∗ onFs (nameAtFQJD (dataBkPath cfg) srvRowShare y.2 J))) := by
  obtain ⟨⟨S, ok, has, ne⟩, hcf⟩ := hfs
  simp only [bootSyncLaw, openSeedMd, hcf, onFs_some hcf]
  letI := S; letI := ok; letI := has
  iintro %y ⟨HA, Hn⟩
  imod nameAtFQJ_syncLaw (GF := GF) _ _ _ _ $$ Hn with ⟨%n, Hlb, Hw⟩
  imodintro
  iexists n
  iframe Hlb
  iintro Hc
  iframe HA
  iapply Hw $$ Hc

/-- A crash-mode backend's stop channels hold its inode tag (`isStopChansM_tagIno`). -/
theorem isStopChansM_tagInoR (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc) (t : Option Ino)
    (Pr : GMap GoString BktData → IProp GF) :
    isStopChansM (GF := GF) γ P W Pk b t Pr ⊢ tagIno γ.db t := by
  unfold isStopChansM isStopChansAtM bModeTag
  iintro ⟨%sc, %dc, %γsc, %γdc, -, -, -, -, -, %gm, %gc, %gt, %gk, %gic, %gout, -, -, Ht⟩
  iexact Ht

end imgFacts

/-! ### Part 2: Born store entry, `Tk` resolution, and recovery take -/

section storeOps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-B, I-F. Restart entry at `BornPh.rest none none`: uses `bootClosed g.γb` (`3 ≤ n`) to establish
`d.db = some D0`, calls `restCB_facts` BEFORE `restCB_lend` for `dbCertS c.γ p D0`, reads `optLb WLb p`
from `dataRepB`, and lends the `db` claim at `BornPh.rest (some (js, hs, hs)) none`. -/
theorem bornRestartEntry [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (R : Roots) (q : Qp)
    (p : Option Nat) (odb : Option backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ notCrashed (GF := GF) -∗ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) -∗ ghostVar g.γpv (1 : Qp).half (p, odb) -∗
      Robust.dataPin g.γR R -∗ osCallPerm (L := atCtxD L) (callKey R c.dd) q ={⊤}=∗
      notCrashed ∗
      ∃ (js : Ino) (hs : NamesH) (D0 : Data),
        ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          (hs.cur !! go!"db" = none ↔ (some D0 : Option Data) = none) ∧ odb = some D0⌝ ∗
        ghostVar g.γpv (1 : Qp).half (p, some D0) ∗
        dbCertS c.γ p D0 ∗ optLb WLb p ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        osCallPerm (L := atCtxD L) (callKey R (config.snapDirOf c.dd)) q ∗
        ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  letI : GooseLocalGS GF := atCtxD L
  iintro Hnc #Hs #Hcl Hv Hpc #HpR Hq
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1, #Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  iunfold bootClosed at Hcl
  icases monoNatLbOwn_valid g.γb (1 : Qp).half n 3 $$ Hn Hcl with %h3
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  have hdb_ne : d.db ≠ none := fun h => by have := hn.2.1 h; omega
  obtain ⟨D0, hdb⟩ : ∃ D0, d.db = some D0 := Option.ne_none_iff_exists'.1 hdb_ne
  icases restCB_facts c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d $$ Hc with ⟨Hc, #HcertP, -⟩
  ihave #Hcert0 := HcertP $$ %D0 %hdb
  ihave #Hcert : dbCertS c.γ d.prov D0 $$ []
  · iapply (dbCertP_false c.γ (by omega) d.prov D0).1 $$ Hcert0
  icases restCB_lend c eqD (n < 3) n (rmLiveB γf WLb) L g.γR g.γM d R q $$ [Hc HpR Hq]
    with ⟨%js, %hs, ⟨%hen, %hck, %hname⟩, #HpJ, Hc1, Hq, Hc⟩
  · iframe Hc HpR Hq
  imod ghostVar_update_halves (BornPh.rest (some (js, hs, hs)) none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hc HK Hst] with -
  · inext; ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest (some (js, hs, hs)) none)
    iframe Hv'
    isplitl [Htr]; · simp only [BornPh.inst]; iexact Htr
    isimp only [dataBodyB]
    iframe Hc HK Hst
    iexists w0
    iframe HB0
    ipureintro; exact hn
  ihave Hq := osCallPerm_congr q hck.symm $$ Hq
  imodintro
  iframe Hnc
  iexists js, hs, D0
  isimp only [hdb] at Hpc
  rw [hdb] at hname
  -- (r21) dataRepB's bound is `WLb ∨ NRw` at `NRw := False` (wal-rec's open flag, r18)
  ihave #Hl2w := optLb_orFalse WLb d.prov $$ Hl2
  iframe Hpc Hcert Hl2w HpJ Hc1 Hq Hv
  ipureintro
  exact ⟨hen, hname, hdb⟩

/-- I-S, I-W. At `BornPh.run u r` with `u < uint.nat j`, the WAL scan's recovery certificate
`SDK (srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j` yields `snapSaved c.γsd j` with 0 credits
(opening `dataStoreB` contradicts a floor bound `monoNatLbOwn γf (uint.nat j)` against `floorCeilB γf γc u`). -/
theorem bornRun_tkSaved (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (u : Nat) (r : GName × Ino × Option Nat × GName) (j : w64) (hj : u < uint.nat j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.run u r) -∗
      (SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j) -∗
      |NC={⊤}=> (ghostVar g.γv (1 : Qp).half (BornPh.run u r) ∗ snapSaved c.γsd j) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs Hv Htk Hnc
  icases Htk with (Hsdk | #Hsv)
  · iunfold SDK at Hsdk
    icases Hsdk with (%hz | ⟨%k, %hk, #Hsd⟩)
    · exfalso; omega
    have ek : k = j := by word
    subst k
    iunfold bkImage.srvSnapSd at Hsd
    icases Hsd with (⟨-, #Hsv⟩ | #Hlb)
    · imodintro; iframe Hnc Hv Hsv
    · iunfold dataStoreB at Hs
      icases Hs with ⟨#Hinv, -, -⟩
      ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb)
        (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
      imod Hacc $$ Hnc with ⟨Hnc, >Hrep, Hclose⟩
      iunfold dataRepB at Hrep
      icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
      icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
      subst hph
      isimp only [BornPh.run, dataBodyB] at Hb
      icases Hb with ⟨-, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, -,
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, Hfr, -⟩, -⟩
      icases floorCeilB_lb γf γc u (uint.nat j) $$ Hfr Hlb with ⟨-, %hle⟩
      exfalso; omega
  · imodintro; iframe Hnc Hv Hsv

/-- I-B, I-S, I-F. Recovery-arm transition from `BornPh.ropen` to taken snapshot:
runs `bornROpen_runName_closed` (`£ 1`), `bornRun_tkSaved` (`£ 0`), and `bornTakeAtCeiling` (`£ 2`),
returning the taken snapshot `Dj`, `snapHeldQ`, `imgPinB`, `□ img L p.1 Dj`, `snapSaved c.γsd p.1`,
and `BornPh.running (some p.1) none (uint.nat (metaIdx D0)) (γo, i0, r, γc)`. -/
theorem bornRestartTake (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js i0 : Ino) (γo γc : GName) (r : Option Nat) (D0 : backend.Data) (γB : BNames) (sd : GoString)
    (htrans : ∀ A B C, eqD A B → eqD B C → eqD A C)
    (j : w64) (hj : uint.nat (metaIdx D0) < uint.nat j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.ropen js γo γc (some D0)) -∗
      ghostVar g.γpv (1 : Qp).half (r, some D0) -∗
      runHBAt c L γf g.γb (γo, i0, r, γc) γB -∗
      onFs (nameAtFQJ (child sd go!"db") srvRowShare i0 js) -∗
      (SDK (bkImage.srvSnapSd c.γsd γf) (uint.nat j) ∨ snapSaved c.γsd j) -∗
      £ 1 -∗ £ 1 -∗ £ 1 -∗
      |NC={⊤}=>
        onFs (nameAtFQJ (child sd go!"db") srvRowShare i0 js) ∗
        monoNatLbOwn γf (uint.nat (metaIdx D0)) ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        Robust.dataPinK g.γK (γo, i0, r, γc) ∗
        ∃ (Dj : Data) (js' isrc : Ino),
          ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc)) ∗
          imgPinB g j Dj ∗ ghostMapElem g.γT j DFrac.discard Dj ∗ □ img L j Dj ∗ snapSaved c.γsd j ∗
          storage.snapHeldQ (snap.snapDBPath (config.snapDirOf c.dd) j) (1 : Qp).half js'
            (fun i' => iprop(⌜i' = isrc⌝)) iprop(True) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hs #Hcl Hv Hpv #Hrun Hname Htk Hlc1 Hlc2 Hlc3 Hnc
  imod bornROpen_runName_closed c img eqD L g γd γf WLb js i0 γo γc r (some D0) D0 γB sd htrans
    $$ Hs Hcl Hv Hpv Hrun Hlc1 [Hname] Hnc with ⟨Hnc, Hname, #Hfl, #Hdir, #Hpk, Hv⟩
  · iright; iframe Hname; ipureintro; simp
  imod bornRun_tkSaved c img eqD L g γd γf WLb (uint.nat (metaIdx D0)) (γo, i0, r, γc) j hj
    $$ Hs Hv Htk Hnc with ⟨Hnc, Hv, #Hsv⟩
  imod bornTakeAtCeiling c img eqD L γd γf WLb g (uint.nat (metaIdx D0)) (γo, i0, r, γc) j hj
    $$ Hlc2 Hlc3 Hs Hv Hsv Hnc with ⟨Hnc, %Dj, %js', %isrc, Hv, #Hip, #Hlit, #Himg, Hheld⟩
  imodintro
  iframe Hnc Hname Hfl Hdir Hpk
  iexists Dj, js', isrc
  iframe Hv Hip Hlit Himg Hsv Hheld

end storeOps

/-! ### Part 3: Explicit named sub-premises for the remaining open tracks -/

section premises
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Sub-premise 1 (commit certificate law at `Pr = True, Hk = True`)**:
`bootOpenLawR` for `openSeedMd` at `Pr = True` (same open track as W02's `hCert`, until `dataR.bootstrapBackend.spec`
carries `srvPr` / `ILAgree` counter half). -/
abbrev bornRestartBootOpenLaw (c : DataNU) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  ∀ (γc γb : GName) (r : Option Nat) (gic gout γo : GName) (D : backend.Data)
    (Lk : TLink GF) (Ir : BNames → IProp GF),
    ⊢ bootOpenLawR c.cl (bootP (storage.openLimit cfg))
        (openSeedMd c γc γb r (kbStageIC c γb) (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γo)
        D Lk Ir (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True))

/-- **Sub-premise 3 (recovery rename + reopen + provenance)**:
after `bornRestartTake` has taken `j` from `snapDirInvH` (giving `Dj`, `js'`, `isrc`, `BornPh.running (some j)`,
`imgPinB`, `ghostMapElem g.γT`, `□ img L j Dj`, `snapSaved c.γsd j`, `snapHeldQ`), provides the rename + reopen
bundle (`bmJ`, `QuJ`, `QcJ`, `QrJ`, `bootOpenLawRF`, `bkRecPartsQ`) whose postcondition yields:
- `dbCertS c.γ (some (uint.nat j)) Dj` and `□ WLb (uint.nat j)` (rename provenance: `codex-1` #92 7679359049),
- `bPathQ γB2.db ... srvRowShare J` (path share),
- `bornRunCode ... γB2 i1 (metaIdx Dj) ∗ monoNatLbOwn γf (uint.nat (metaIdx Dj)) ∗ snapDirInvH` (`DM.Qd`). -/
structure BornRestartRecData (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd γf : GName) (WLb : Nat → IProp GF) where
  bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF
  QuJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  QrJ : w64 → Data → Fs.Ino → IProp GF
  /-- Given the taken snapshot and old backend's path/handle, supplies `bootOpenLawRF` and `bkRecPartsQ`. -/
  hRec :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    ∀ (g : DataGB) (js i0 js' isrc : Ino) (γo γc : GName) (r : Option Nat) (D0 Dj : Data)
      (j : w64) (γoB : BNames) (Lk : TLink GF) (Ir : BNames → IProp GF),
      uint.nat (metaIdx D0) < uint.nat j →
      ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
        ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc)) -∗
        runHBAt c L γf g.γb (γo, i0, r, γc) γoB -∗
        bPathQ γoB.db (config.backendPathOf cfg.DataDir') srvRowShare js -∗
        imgPinB g j Dj -∗ ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗ snapSaved c.γsd j -∗
        |NC={⊤}=>
          bootOpenLawRF c.cl (bootP (storage.openLimit cfg)) (bmJ j Dj) Dj Lk Ir (fun _ _ => iprop(True))
            (fun _ _ => iprop(True)) (fun Hk => Hk = fun _ _ => iprop(True)) ∗
          ∀ (P : BParams) (W Pk : BNames → IProp GF),
            bkRecPartsQ cfg j Dj γoB (some i0) (some (1 : Qp).half) js' (fun i' => iprop(⌜i' = isrc⌝))
              srvRowShare (some (1 : Qp).half) (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk
  /-- On recovery success, `openOutM` + `RecPost` yields the crash tag `some i1`, path share,
  certificate + WAL provenance `□ WLb (uint.nat j)`, and `DM.Qd`. -/
  hPost :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    ∀ (j : w64) (Dj : Data) (is i1 : Fs.Ino) (γB : BNames) (P : BParams) (W Pk : BNames → IProp GF)
      (Hk : BNames → Data → IProp GF),
      ⊢ openOutM (config.backendPathOf cfg.DataDir') γB P W Pk cfg.UnsafeNoFsync' (QcJ j) i1 (bmJ j Dj is)
          (fun _ _ => iprop(True)) Hk -∗
        |NC={⊤}=>
          ⌜((bmJ j Dj is).at i1).tagOf = some i1⌝ ∗
          (∃ J : Fs.Ino, bPathQ γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) ∗
          dbCertS c.γ (some (uint.nat j)) Dj ∗ □ WLb (uint.nat j) ∗
          bornRunCode c img eqD L γd γf WLb γB i1 (metaIdx Dj) ∗
          monoNatLbOwn γf (uint.nat (metaIdx Dj)) ∗
          snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb)

/-- **Sub-premise 3 (`Pr`-general, existential `Hk` version of `BornRestartRecData`)**:
parameterized by an arbitrary lock resource `Pr` and receiving the `openSeedMd` `bootOpenLawRF` factory
(supplied by `openCertBR_bootOpenLawRF_fam` in `dataR.bootstrapBackend_holdsB_Pr`), so the recovery-arm
proof never hardcodes `Pr = True, Hk = True` and never has to re-prove `bootOpenLawRF`. -/
structure BornRestartRecDataPr (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γd γf : GName) (WLb : Nat → IProp GF) where
  bmJ : w64 → Data → Fs.Ino → BModeF HasLC.hasLC GF
  QuJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  QcJ : w64 → Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  QrJ : w64 → Data → Fs.Ino → IProp GF
  /-- Given the taken snapshot, old backend's path/handle, and the `openSeedMd` `bootOpenLawRF` factory
  at the caller's `Pr` and `HkOk := fun _ => True`, supplies `bootOpenLawRF` for `bmJ j Dj` and `bkRecPartsQ`. -/
  hRec :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    ∀ (g : DataGB) (js i0 js' isrc : Ino) (γo γc : GName) (r : Option Nat) (D0 Dj : Data)
      (j : w64) (γoB : BNames) (Lk : TLink GF) (Ir : BNames → IProp GF)
      (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF),
      uint.nat (metaIdx D0) < uint.nat j →
      ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
        ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none (uint.nat (metaIdx D0)) (γo, i0, r, γc)) -∗
        runHBAt c L γf g.γb (γo, i0, r, γc) γoB -∗
        bPathQ γoB.db (config.backendPathOf cfg.DataDir') srvRowShare js -∗
        imgPinB g j Dj -∗ ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗ snapSaved c.γsd j -∗
        (∀ (γc' : Fs.Ino → GName) (r' : Option Nat)
            (IC' : Fs.Ino → Data → Data → IProp GF) (Out' : Fs.Ino → Data → IProp GF)
            (gic' gout' γt' : Fs.Ino → GName),
          bootOpenLawRF c.cl (bootP (storage.openLimit cfg))
            (fun is => openSeedMd c (γc' is) g.γb r' (IC' is) (Out' is) (gic' is) (gout' is) (γt' is))
            Dj Lk Ir (fun _ _ => iprop(True)) Pr (fun _ => True)) -∗
        |NC={⊤}=>
          bootOpenLawRF c.cl (bootP (storage.openLimit cfg)) (bmJ j Dj) Dj Lk Ir (fun _ _ => iprop(True))
            Pr (fun _ => True) ∗
          ∀ (P : BParams) (W Pk : BNames → IProp GF),
            bkRecPartsQ cfg j Dj γoB (some i0) (some (1 : Qp).half) js' (fun i' => iprop(⌜i' = isrc⌝))
              srvRowShare (some (1 : Qp).half) (bmJ j Dj) (QuJ j) (QcJ j) (QrJ j Dj) P W Pk
  /-- On recovery success, `openOutM` (at arbitrary `Pr` and existential `Hk`) yields the crash tag `some i1`,
  path share, certificate + WAL provenance `□ WLb (uint.nat j)`, and `DM.Qd`. -/
  hPost :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
    ∀ (j : w64) (Dj : Data) (is i1 : Fs.Ino) (γB : BNames) (P : BParams) (W Pk : BNames → IProp GF)
      (Pr : BNames → GMap GoString backend.BktData → IProp GF)
      (Hk : BNames → Data → IProp GF),
      ⊢ openOutM (config.backendPathOf cfg.DataDir') γB P W Pk cfg.UnsafeNoFsync' (QcJ j) i1 (bmJ j Dj is)
          Pr Hk -∗
        |NC={⊤}=>
          ⌜((bmJ j Dj is).at i1).tagOf = some i1⌝ ∗
          (∃ J : Fs.Ino, bPathQ γB.db (config.backendPathOf cfg.DataDir') srvRowShare J) ∗
          dbCertS c.γ (some (uint.nat j)) Dj ∗ □ WLb (uint.nat j) ∗
          bornRunCode c img eqD L γd γf WLb γB i1 (metaIdx Dj) ∗
          monoNatLbOwn γf (uint.nat (metaIdx Dj)) ∗
          snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb)

end premises

end Skel
end etcd_dist
end EtcdGrove
end Perennial
