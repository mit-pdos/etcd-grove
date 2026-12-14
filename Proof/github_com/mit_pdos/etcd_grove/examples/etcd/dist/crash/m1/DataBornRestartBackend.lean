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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRunRen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentMeta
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

/-- `srvImageOn` at a nonzero index `j` implies `Robust.dbLive D` (`(D !! go!"meta").isSome`). -/
theorem srvImageOn_dbLive (γ : SrvRaft) (j : w64) (D : backend.Data) (hj : j ≠ W64 0) :
    srvImageOn (GF := GF) γ j D ⊢ ⌜Robust.dbLive D⌝ := by
  unfold srvImageOn dbImageOn
  iintro ⟨⟨%γk, -, %A, %u, -, %hf, -⟩, -⟩
  ipureintro
  have hci := hf.2.1.1
  simp only [encMeta, hj, ↓reduceIte, backend.dget, backend.bktOf,
    go_etcd_io.etcd.server.v3.storage.schema.metaName] at hci
  unfold Robust.dbLive
  cases h : D !! go!"meta" with
  | none => simp [h] at hci
  | some _ => rfl

/-- `srvImageOn` together with `srvRaftLogInv` supplies the membership witness `confAt ∗ confRowW`. -/
theorem srvImageOn_confRowW [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (γ : SrvRaft) (j : w64) (D : backend.Data) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ srvImageOn γ j D ⊢
      |={⊤}=> ∃ m : Membership, confAt γ.cl (uint.nat j) m ∗ confRowW γ.cl j D m := by
  iintro ⟨#Hinv, #Himg⟩
  iunfold srvImageOn at Himg
  icases Himg with ⟨⟨%γk, %hk, Hdb⟩, -⟩
  iunfold dbImageOn at Hdb
  icases Hdb with ⟨%A, %u, #HA, %hf, -⟩
  obtain ⟨hlen, ⟨-, -, ⟨f, -, hr⟩, -⟩, -⟩ := hf
  have hi : uint.nat j = A.length := by
    have := uint_nat_eq j; change uint.Z j = 0 + A.length at hlen; omega
  have hD : memBktOf D = memBktOf (restModel (W64 0) γ.boot A).bk := by
    unfold memBktOf
    rw [hr go!"members" (by decide) (by unfold auth.authBkts; decide),
      restLeasesWith_lookup_other _ _ _ _ (by decide), hk.1]
    rfl
  iapply srv_confFromMembers ⟨γ, [], W64 0⟩ A D j hi hD ⊤ (by simp) (by simp)
  iframe Hinv HA

/-- `walLbF` is downward monotone in the index `j`. -/
theorem walLbF_mono {P : Skel.Model.Params}
    (αw : Robust.WalAbs → Skel.Model.WalAbsG P.Md (Skel.Model.RS P))
    (γf : GName) (j k : Nat) (hjk : j ≤ k) :
    walLbF (GF := GF) αw γf k ⊢ walLbF (GF := GF) αw γf j := by
  unfold walLbF
  iintro (⟨%κ, #Hp, #Hl⟩ | ⟨%w0, #Hb, %hw⟩)
  · ileft; iexists κ; iframe Hp
    iunfold rnCommitLb at Hl
    iunfold rnCommitLb
    iapply monoNatLbOwn_le j hjk $$ Hl
  · iright; iexists w0; iframe Hb
    ipureintro
    refine ⟨?_, fun hj => hw.2 (by omega)⟩
    intro md H m he i hi hm
    exact Nat.le_trans hjk (hw.1 md H m he i hi hm)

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
discharged below by `bornRestartRec_bundle` + `bornRestartRec_open` over `bornInstall_rep`,
`cmtKc_takeAt`/`cmtKc_untake`, `bornInstall_openStep`, `floorCeilB_install`, `bornInstall_rows`,
and `bornOpen_runPin`. -/

private theorem bornRec_openMasks (p : GoString) :
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs p)) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN
    (↑cmtN : CoPset) ⊆ E ∧ (↑memberUN : CoPset) ⊆ E := by
  intro E
  have hm : (↑memberUN : CoPset) ## ↑dataBN := by
    unfold memberUN dataBN; exact ndot_ne_disjoint nroot (by decide)
  have hd : (↑memberUN : CoPset) ## ↑(dbNs p) := by
    unfold memberUN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑bN : CoPset) ## ↑(dbNs p) := by
    unfold bN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h2 : (↑(dbNs p) : CoPset) ## ↑bN := fun q h => h1 q ⟨h.2, h.1⟩
  have hc : (↑(dbNs p) : CoPset) ## ↑cmtN := by
    unfold cmtN; exact ndot_preserve_disjoint_r _ h2
  have hcD : (↑cmtN : CoPset) ## ↑dataBN := by
    unfold cmtN bN dataBN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hcO : (↑cmtN : CoPset) ## ↑osN := by
    unfold cmtN bN osN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hcS : (↑cmtN : CoPset) ## ↑osShN := by
    unfold cmtN bN osShN; exact ndot_preserve_disjoint_l _ (ndot_ne_disjoint nroot (by decide))
  have hmO : (↑memberUN : CoPset) ## ↑osN := by
    unfold memberUN osN; exact ndot_ne_disjoint nroot (by decide)
  have hmS : (↑memberUN : CoPset) ## ↑osShN := by
    unfold memberUN osShN; exact ndot_ne_disjoint nroot (by decide)
  have ins : ∀ q, q ∉ (↑(dbNs p) : CoPset) → q ∉ (↑osN : CoPset) →
      q ∉ (↑osShN : CoPset) → q ∉ (↑dataBN : CoPset) → q ∈ E := fun q hdb ho hs hdn =>
    LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2 ⟨LawfulSet.mem_diff.2
      ⟨LawfulSet.mem_diff.2 ⟨CoPset.mem_full, hdb⟩, ho⟩, hs⟩, hdn⟩
  constructor
  · intro q hq
    exact ins q (fun h => hc q ⟨h, hq⟩) (fun h => hcO q ⟨hq, h⟩) (fun h => hcS q ⟨hq, h⟩) (fun h => hcD q ⟨hq, h⟩)
  · intro q hq
    exact ins q (fun h => hd q ⟨hq, h⟩) (fun h => hmO q ⟨hq, h⟩) (fun h => hmS q ⟨hq, h⟩) (fun h => hm q ⟨hq, h⟩)

private theorem quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by simp only [Qp.val_add, Qp.val_quarter, Qp.val_half, Qp.val_one]; grind)

/-- I-B, I-S, I-F. Rename step of restart recovery with explicit old run tuple `(γo, i0, r, γc)`
preserved in the postcondition (wrapping `bornInstall_rep`). -/
theorem bornRestartRec_renStep [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)] (j : w64) (J i0 : Ino) (u : Nat)
    (r_tup : GName × Ino × Option Nat × GName) (D : Data) (γoB : BNames)
    (F : Ino → IProp GF) (dsn : GoString)
    (hdst : config.backendPathOf c.dd = child dsn go!"db")
    (hlive : Robust.dbLive D) (hg : gnAtB g γf) (hu : u < uint.nat j) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    img L = srvImageM c.γ →
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r_tup) -∗
      bornMember c L γd -∗ imgPinB g j D -∗ ghostMapElem g.γT j DFrac.discard D -∗
      □ img L j D -∗ snapSaved c.γsd j -∗
      dbCertS c.γ (some (uint.nat j)) D -∗ □ WLb (uint.nat j) -∗
      (∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J) -∗
      renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (config.backendPathOf c.dd)
        γoB.db (some (1 : Qp).half) (some srvRowShare) J F
        (fun i => iprop(ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r_tup true) ∗
          bornInstallReceipt c L γd j ∗ F i)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro hImg
  iintro #Hs Hv #Hmem #Hpin #Hlit #Hi #Hsaved #Hcert #Hw ⟨%R, #HpR, %hok, #HR, #Hpath⟩
  ihave #Himg : srvImageM c.γ j D $$ []
  · rw [← hImg]; iexact Hi
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  iunfold renStep
  iright
  isimp only [onFs_eq, fracPlus, srvRowShare]
  iintro %R' %dd %bs %bt %i %old %h %hd %l1 %l2 %hp - Hsrc Hdst HF
  obtain ⟨hsrc, hdst', hbs, hbt, hs, ht⟩ := hp
  rw [bootSnap.snapDBPath_child] at hsrc
  have eb := (snapCrash.child_inj (snap.snapDBName_nameOk j) hbs hsrc).2
  have et := (snapCrash.child_inj (show NameOk go!"db" by unfold NameOk; decide) hbt
    (hdst.symm.trans hdst')).2
  subst bs; subst bt
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [snap.snapDBName j]) (.own l1) h ∗
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own l2) hd ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u r_tup) ∗ F i)
    $$ [] [Hsrc Hdst Hv HF]
  rotate_left
  · iframe Hv HF
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    iExactEq Hdst; rfl
  iintro !> ⟨Hsrc, Hdst, Hv, HF⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornInstall_rep c L g γd γf eqD WLb R j J old i h hd l1 l2 u r_tup D none hg hsto.2.1
      hlive hs ht hok hu
    $$ Hmem Himg Hsaved Hpin Hlit Hcert Hw HpR HR Hpath Hv Hrep Hsrc Hdst Hnc
    with ⟨Hnames, Hnc, Hmove⟩
  imodintro
  iframe Hnames Hnc
  isplit
  · iintro Hnames
    imod Hmove $$ %none [Hnames] with ⟨Hout, Hrep, Hv, -⟩
    · isimp only [renFileOut, Fs.logOut, Fs.claimOut]; iframe Hnames
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hout
    icases Hout with ⟨-, Hsrc, Hdst⟩
    imodintro
    isplitl [Hsrc]; · iExactEq Hsrc; rfl
    isplitl [Hdst]; · iExactEq Hdst; rfl
    isplitl [Hv]; · iExactEq Hv; rfl
    iexact HF
  iintro %o Hout
  imod Hmove $$ %o Hout with ⟨Hout, Hrep, Hv, Hav⟩
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  isplitl [Hout]; · iExactEq Hout; rfl
  iintro %ho
  isimp only [ho] at Hv
  iframe Hv Hav HF

/-- `cmtKc_takeAt` for arbitrary `Hk` and `Pr` on `cmtInvKc` (only `cmtInvLastR` is used). -/
private theorem cmtKc_takeAt_hk (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (E : CoPset) (D : Data)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (hE : (↑cmtN : CoPset) ⊆ E) (L : GooseLocalGS GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    cmtInvKc γ P W Pk i0 KB IC Out gic gout γt Hk Pr ∗ recClosedAt γ D ∗ token γt ∗ notCrashed ⊢
      |={E}=> notCrashed ∗ bStopped γ ∗ ∃ Dl : Data, dbFileDurC i0 D ∗ KB Dl D := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hinv, #Hra, Htok, Hnc⟩
  ihave #Hrc := recClosed_of_at γ D $$ Hra
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, -, -, -, -, -, >Hct⟩ | ⟨>#Hst, Hb⟩)
  · iexfalso; iapply recTokF_recClosed γ; iframe Hct Hrc
  icases Hb with (⟨%Dl, %Dn, -, -, >Hct⟩ | ⟨%Dn, >#Hra', Hb⟩)
  · iexfalso; iapply recTok_recClosed γ; iframe Hct Hrc
  ihave %hDn := recClosedAt_agree γ Dn D $$ [Hra' Hra]
  · iframe Hra' Hra
  subst hDn
  icases Hb with (⟨%Dl, >Hfd, HK⟩ | >Ht)
  rotate_left
  · iexfalso; iapply token_exclusive γt $$ Htok Ht
  haveI := hKBt Dl Dn
  icases HK with >HK
  imod Hclose $$ [Htok] with -
  · inext; ileft; iunfold cmtBodyLast; iright; iframe Hst; iright; iexists Dn; iframe Hra; iright; iexact Htok
  imodintro; iframe Hnc Hst; iexists Dl; iframe Hfd HK

/-- `cmtKc_untake` for arbitrary `Hk` and `Pr` on `cmtInvKc` (only `cmtInvLastR` is used). -/
private theorem cmtKc_untake_hk (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (KB IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout γt : GName)
    (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF) (E : CoPset) (Dl Dn : Data)
    (hE : (↑cmtN : CoPset) ⊆ E) (hfs : ∃ c, theFs GF = some c) (L : GooseLocalGS GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    cmtInvKc γ P W Pk i0 KB IC Out gic gout γt Hk Pr ∗ bStopped γ ∗ recClosedAt γ Dn ∗ dbFileDurC i0 Dn ∗ KB Dl Dn ⊢
      |={E}=> token γt := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨#Hinv, #Hst, #Hra, Hfd, HK⟩
  ihave #Hrc := recClosed_of_at γ Dn $$ Hra
  iunfold cmtInvKc at Hinv
  icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  iinv Hinv with Hb Hclose <;> try exact hE
  icases Hb with (Hb | ⟨-, >Ht⟩)
  rotate_left
  · imod Hclose $$ [Hfd HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iframe Hst; iright; iexists Dn; iframe Hra; ileft; iexists Dl; iframe Hfd HK
    imodintro; iexact Ht
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl', -, -, -, -, -, >Hct⟩ | ⟨-, Hb⟩)
  · iexfalso; iapply recTokF_recClosed γ; iframe Hct Hrc
  icases Hb with (⟨%Dl', %Dn', -, -, >Hct⟩ | ⟨%Dn', -, Hb⟩)
  · iexfalso; iapply recTok_recClosed γ; iframe Hct Hrc
  icases Hb with (⟨%Dl', >Hfd', -⟩ | >Ht)
  · iexfalso; iapply dbFileDurC_excl i0 Dn Dn' hfs; iframe Hfd Hfd'
  imod Hclose $$ [Hfd HK] with -
  · inext; ileft; iunfold cmtBodyLast; iright; iframe Hst; iright; iexists Dn; iframe Hra; ileft; iexists Dl; iframe Hfd HK
  imodintro; iexact Ht

set_option maxHeartbeats 3200000 in
/-- I-B, I-S, I-F. Post-rename open (`fileAtID -> newFileM`) for restart recovery:
reclaims the old closed backend's `kbStageB` via `cmtKc_takeAt` (with `cmtKc_untake` on abort),
runs `bornInstall_openStep`, raises the floor via `floorCeilB_install` and updates `takeRowB`/`recRowB`
via `bornInstall_rows`, registers the new `bkRecAt` into `runPinB` via `bornOpen_runPin`, and closes
`dataRepB` at `BornPh.run (uint.nat j) (γo', is, some (uint.nat j), γc')`. -/
theorem bornRestartRec_open [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hdd : c.dd = cfg.DataDir') (hnf : cfg.UnsafeNoFsync' = false) (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γo γc : GName) (r0 : Option Nat) (u : Nat)
    (γo' γc' gic' gout' : GName) (j : w64) (Dj : Data) (is J : Ino)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf)
    (P : BParams) (W Pk : BNames → IProp GF) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := fun D => monoNatLbOwn γc' (uint.nat (metaIdx D));
    let bm := openSeedMd c γc' g.γb (some (uint.nat j)) (kbStageIC c g.γb) Out' gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
        monoNatLbOwn γf (uint.nat j) ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
        monoNatLbOwn γf (uint.nat j) ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        □ WLb (uint.nat j) ∗
        (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')));
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(∃ (i0 : Ino) (γoB : BNames) (D0' : Data),
        ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true) ∗
        bornInstallReceipt c L γd j ∗
        runHBAt c L γf g.γb (γo, i0, r0, γc) γoB ∗
        recClosedAt γoB D0');
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      imgPinB g j Dj -∗ ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      dbCertS c.γ (some (uint.nat j)) Dj -∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      □ WLb (uint.nat j) -∗
      -- (I-S; WAL lead 90) the floor's witness at the restart (the member's `codeW`): the install raises the floor
      floorNz γf -∗
      (∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J) -∗
      token γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      monoNatLbOwn γc' (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 -∗
      fileAtID (config.backendPathOf cfg.DataDir') srvRowShare is J Qr -∗
      newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' Dj Qu Qc P W Pk bm := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc Qr
  iintro #Hs #HclB #Hpin #Hlit #Hi #HcertJ #Hdir #Hw0 #Hfnz ⟨%R0, #HpR0, %hok0, #HR0, #Hpath0⟩
    Htok' Hcap' #HcapLb' #Hgic' #Hgout' Hlc1 Hlc2 Hfid
  ihave #HimgJ : srvImageM c.γ j Dj $$ []
  · rw [← hImg]; iexact Hi
  icases recv_image_lb c.γ j Dj $$ HimgJ with ⟨%Cj, #HclCj, %hCj⟩
  have hj_meta : uint.nat (metaIdx Dj) = uint.nat j := congrArg uint.nat hCj.2
  ihave #Hstore := Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, #Hhand, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  have hpath_eq : config.backendPathOf cfg.DataDir' = child (config.snapDirOf cfg.DataDir') go!"db" := rfl
  iunfold fileAtID at Hfid
  isimp only [onFs_eq] at Hfid
  icases Hfid with ⟨Hnf, %i0, %γoB, %D0', Hv, #Hrec, #Hrun0, #Hrc0⟩
  iunfold nameAtFQJD at Hnf
  icases Hnf with ⟨%R1, %d1, %b1, %dq1, %qc1, %h, %hp1, #Hos, #Hsh1, Hps1, Hcp1, Hnm1, #Hdur⟩
  obtain ⟨hp_ch, hnb1, hcur1, hfits1⟩ := hp1
  have hdb_ok : NameOk go!"db" := by unfold NameOk; decide
  obtain ⟨hd1, hb1⟩ := snapCrash.child_inj hdb_ok hnb1 (hpath_eq.symm.trans hp_ch)
  subst d1; subst b1
  have hcp_sp := osCallPerm_split (L := atCtxD L) (callKey R1 (config.snapDirOf cfg.DataDir')) qc1.half qc1.half
  rw [Qp.half_add_half] at hcp_sp
  icases hcp_sp.1 $$ Hcp1 with ⟨HcpA, HcpB⟩
  icases osPathS_dfracHalf (L := atCtxD L) R1 (config.snapDirOf cfg.DataDir') dq1 J $$ Hps1 with ⟨HpsA, HpsB⟩
  have hnm_sp := osNames_frac (L := atCtxD L) J (.only [go!"db"]) Qp.quarter Qp.quarter h
  rw [quarter_add_quarter] at hnm_sp
  isimp only [srvRowShare] at Hnm1
  icases hnm_sp.1 $$ Hnm1 with ⟨HnqA, HnqB⟩
  iunfold newFileM
  dsimp only [bm, openSeedMd]
  isplitr; · ipureintro; exact hnf
  isplitr [Hgic' Hgout']
  rotate_left
  · iframe Hgic' Hgout'
    isplitr
    · iapply kbStageB_stepI
    · iapply kbStageB_syncCap
  isimp only [onFs_eq]
  iexists J, go!"db", .only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  isplitr
  · ipureintro
    refine ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun Jx hJx => by simp [hcur1] at hJx⟩
  isplitl [HpsA HcpA]
  · iunfold nameDirF
    iexists R1, config.snapDirOf cfg.DataDir', dfracHalf dq1, qc1.half
    iframe Hos Hsh1 HpsA HcpA
    ipureintro; exact ⟨hpath_eq, hdb_ok, hfits1⟩
  isplitl [HnqA]
  · dsimp only [osCrOwn]; iexact HnqA
  -- Continuation `Qu -> Qc` outside `osAUnc`
  isplitr [HpsB HcpB]
  rotate_left
  · iintro %x %oc %hcr ⟨%hx1, Hv', #Hfl', Hnq2⟩ HcrO
    isimp only [onFs_eq] at Hnq2
    icases Hnq2 with ⟨%h2, %hcur2, Hnq2⟩
    rcases oc with _ | ⟨y, s, i'⟩
    · isimp only [osCrOutO, crOut] at HcrO
      have ex2 : x.2 = is := by
        simp only [crIno, hcur1, Option.some.injEq, Fs.Node.file.injEq] at hcr
        exact hcr.symm
      subst ex2
      ihave %eh := osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ h h2 $$ HcrO Hnq2
      subst h2
      ihave Hnm_full : osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own srvRowShare) h $$ [HcrO Hnq2]
      · isimp only [srvRowShare]; iapply hnm_sp.2; iframe HcrO Hnq2
      dsimp only [Qc]
      iframe Hv' Hfl' Hdir Hw0
      iexists J
      isimp only [onFs_eq]
      iunfold nameAtFQJ
      iexists R1, config.snapDirOf cfg.DataDir', go!"db", dfracHalf dq1, qc1.half, h
      iframe Hos Hsh1 HpsB HcpB Hnm_full
      ipureintro; exact ⟨hpath_eq, hdb_ok, hcur1, hfits1⟩
    · isimp only [osCrOutO, crOut] at HcrO
      icases HcrO with ⟨%hnone, -, -⟩
      exfalso
      have h1 := hnone.1
      rw [hcur1] at h1
      cases h1
  -- Atomic update `osAUnc`
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true) ∗
    token γo' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) ∗ £ 1 ∗ £ 1) _
    $$ [] [HnqB Hv Htok' Hcap' Hlc1 Hlc2]
  rotate_left
  · iframe HnqB Hv Htok' Hcap' Hlc1 Hlc2
  iintro !> ⟨HnqB, Hv, Htok', Hcap', Hlc1, Hlc2⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc (dataBN_sub_openMaskB (config.backendPathOf cfg.DataDir')) $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1, #Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [BornPh.inst] at Htr
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok0, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, ei0, er0, eγc⟩ : γo = γt2 ∧ i0 = i02 ∧ r0 = d.prov ∧ γc = γc2 := by
    simpa only [Prod.mk.injEq] using hrtup2
  subst eγt; subst ei0; subst er0; subst eγc
  ihave %eR2 := dataPin_agreeB g.γR R2 R0 $$ HpR2 HpR0
  subst R2
  ihave %hJ_eq : ⌜J = js2 ∧ J = J⌝ $$ []
  · iapply bornInstall_directory c L R0 jd js2 J J hok0 hrd2
    iframe HR0 Hpath0 H3
  have eJ : J = js2 := hJ_eq.1
  subst js2
  -- Reclaim old `kbStageB` via `cmtKc_takeAt`
  iunfold runHBAt at Hrun0
  icases Hrun0 with ⟨%P0, %W0, %Pk0, %gic0, %gout0, %Hk0, %Pr0, #Hci0⟩
  isimp only at Hci0
  have hmasks := bornRec_openMasks (config.backendPathOf cfg.DataDir')
  imod cmtKc_takeAt_hk γoB P0 W0 Pk0 i0 (kbStageB c γc g.γb d.prov) (kbStageIC c g.γb)
      (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic0 gout0 γo Hk0 Pr0 _ D0'
      (fun _ _ => inferInstance) hmasks.1 L $$ [$Hci0 $Hrc0 $Htok0 $Hnc]
    with ⟨Hnc, #Hst0, %Dl0, Hfd0, HK0⟩
  iunfold kbStageB at HK0
  icases HK0 with ⟨%n0, Hn0, Hds0, %hpre0, Hcap0⟩
  iunfold bootClosed at HclB
  ihave %hn03 := monoNatLbOwn_valid g.γb (1 : Qp).half n0 3 $$ Hn0 HclB
  ihave %hn_eq := monoNatAuthOwn_agree g.γb (1 : Qp).half (1 : Qp).half n n0 $$ Hn Hn0
  have en0 : n0 = n := hn_eq.2.symm
  subst n0
  -- Build new `kbStageB c γc' g.γb (some (uint.nat j)) Dj Dj` borrowing `Hn0`
  ihave HK1 : kbStageB c γc' g.γb (some (uint.nat j)) Dj Dj $$ [Hn0 Hcap']
  · iunfold kbStageB
    iexists n
    iframe Hn0 Hcap'
    isplitr
    · iunfold dsKBP
      iexists Cj
      isplitr; · iExactEq HclCj; rfl
      isplitr; · ipureintro; exact ⟨hCj.1, hCj.1, Nat.le_refl _⟩
      ihave #HcpJ : dbCertP c.γ (n < 3) (some (uint.nat j)) Dj $$ []
      · iapply (dbCertP_false c.γ (by omega) (some (uint.nat j)) Dj).2 $$ HcertJ
      iframe HcpJ
      iintro %h; exact absurd rfl h
    · ipureintro; intro hn0; omega
  -- Run `bornInstall_openStep`
  imod bornInstall_openStep c L g γd WLb R0 j J i0 is hs2 h d Dj hlive hpr.2.1 hpr.2.2.2 hcur1 _ hmasks.2
      $$ Hrec HimgJ Hlit Hdur [Hd Hpv Hpv2] Hdbn HnqB Hnc
    with ⟨%hj_eq, #Hcert', #Hw, Hnames, Hfile, Hnc, Hmember⟩
  · dsimp only; iframe Hd Hpv Hpv2
  imodintro
  isimp only at Hnames
  iframe Hnames Hfile HK1 Hnc
  isplit
  · -- Abort: undo `bornInstall_openStep`, return `Hn0` to `HK0`, `cmtKc_untake`, re-close `dataBN`
    iintro ⟨Hnames, Hfile, HK1⟩
    icases Hmember with ⟨Hab, -⟩
    imod Hab $$ Hnames Hfile with ⟨⟨Hd, Hpv, Hpv2⟩, Hdbn, HnqB⟩
    iunfold kbStageB at HK1
    icases HK1 with ⟨%n1, Hn1, -, -, Hcap'⟩
    ihave %hn1_eq := monoNatAuthOwn_agree g.γb (1 : Qp).half (1 : Qp).half n n1 $$ Hn Hn1
    have en1 : n1 = n := hn1_eq.2.symm
    subst n1
    ihave HK0' : kbStageB c γc g.γb d.prov Dl0 D0' $$ [Hn1 Hds0 Hcap0]
    · iunfold kbStageB; iexists n; iframe Hn1 Hds0 Hcap0; ipureintro; exact hpre0
    imod cmtKc_untake_hk γoB P0 W0 Pk0 i0 (kbStageB c γc g.γb d.prov) (kbStageIC c g.γb)
        (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic0 gout0 γo Hk0 Pr0 _ Dl0 D0'
        hmasks.1 hsto.2.1 L $$ [$Hci0 $Hst0 $Hrc0 $Hfd0 $HK0'] with Htok0
    imod Hclose $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Hmr Hsc Hdbn Hpk Htok0 Htk
        Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2] with -
    · inext; ileft
      iunfold dataRepB
      iexists d
      iframe Hd Hl1 Hl2 Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running (some j) none u (γo, i0, d.prov, γc) true)
      iframe Hv'
      isimp only [BornPh.inst, dataBodyB]
      iframe Htr Hsn Hfl0
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, J, i0, hd2, hm2, hs2, γo, γk, γl, γh, γc, nl2
      iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hpk Hps Htok0 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
    imodintro
    isimp only at HnqB
    isplitl [HnqB]; · iExactEq HnqB; rfl
    iframe Hv Htok' Hcap' Hlc1 Hlc2
  · -- Commit: run `bornInstall_openStep` commit, raise floor, update rows, `bornOpen_runPin`, close `dataBN` at `BornPh.run`
    iintro %y ⟨%hcr, #Hrec1, Hout⟩
    icases Hmember with ⟨-, Hco⟩
    imod Hco $$ %y.1 %y.2 %hcr Hout with ⟨⟨%hy1, %hy2⟩, ⟨Hd, Hpv, Hpv2⟩, Hhalf, Hq⟩
    have ey2 : y.2 = is := hy2
    subst ey2
    isimp only at Hhalf Hq
    imod floorCeilB_install γf γc γc' u (uint.nat j) (Nat.le_of_lt hu) $$ Hfr [HcapLb'] [] with ⟨Hfr', #Hfl1⟩
    · rw [← hj_meta]; iexact HcapLb'
    · iintro !> -; iexact Hfnz
    icases bornInstall_rows g γf WLb hW j (by omega) Dj d $$ [$Htr $Hrow $Hfl1 $Hw]
      with ⟨Htr', Hrow', #Hlp', -⟩
    imod bornOpen_runPin c img L g γf WLb y.2 (some (uint.nat j)) Dj γo' γc' Out' gic' gout'
        (config.backendPathOf cfg.DataDir') P W Pk $$ Hhand Hlc1 Hlc2 Hrec1 with Hpin'
    imod ghostVar_update_halves (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) g.γv _ _
      $$ Hv Hv' with ⟨Hv, Hv'⟩
    iunfold nameCrash at Hdur
    icases Hdur with ⟨%nl1, #Hcl1, %hcl1⟩
    imod Hclose $$ [Hd Hpv Hrow' Hn Hpf Hv' Htr' Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk
        Hc1 Hc2 Hc3 Hfr' Hroot Hpv2] with -
    · inext; ileft
      iunfold dataRepB
      iexists (daRenDone (uint.nat j) Dj d)
      iframe Hd Hpv Hrow'
      isplitr; · simp only [daRenDone, optLb]; ipureintro; trivial
      isplitr
      · simp only [daRenDone]
        iapply optLb_orInl WLb iprop(False) (some (uint.nat j)) $$ Hlp'
      iexists n
      iframe Hn Hpf
      iexists (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc'))
      iframe Hv'
      isimp only [BornPh.run, BornPh.inst, dataBodyB]
      iframe Htr'
      isplitr; · ipureintro; exact ⟨rfl, rfl, (fun _ h => by cases h), rfl⟩
      isplitl [Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2]
      · iexists R0, jd, jm, J, y.2, hd2, hm2, h, γo', γk, γl, γh, γc', nl1
        isimp only [daRenDone, runDbB, runLendB, lendBB]
        iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Hps Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2
        isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl1, hcur1, trivial, hne1⟩
        iunfold commitLbOr; iright; iexact Hcl1
      isplitr
      · simp only [daRenDone]
        cases hj' : d.snaps !! uint.nat j with
        | none =>
          have he : GMap.delete (uint.nat j) d.snaps = d.snaps := by
            apply GMap.ext_iff'.2
            intro t
            by_cases ht : t = uint.nat j
            · subst t; rw [GMap.lookup_delete, hj']
            · rw [GMap.lookup_delete_ne _ (Ne.symm ht)]
          rw [he]; iexact Hsn
        | some Dold =>
          icases (BigSepM.bigSepM_delete (Φ := fun t D => iprop(∃ (k : w64) (V : backend.Data),
            ⌜uint.nat k = t ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V)) hj').1 $$ Hsn with ⟨-, Hrest⟩
          iexact Hrest
      · iintro !> %D1 %hD1
        simp only [daRenDone] at hD1
        cases hD1
        rw [hj_meta]; iexact Hfl1
    imodintro
    dsimp only [Qu]
    iframe Hv Hfl1
    isplitr; · ipureintro; exact hy1
    isimp only [onFs_eq]
    iexists h
    iframe Hq
    ipureintro; exact hcur1

/-- I-B, I-S, I-F. Complete `bkRecPartsQ` recovery bundle for `bootstrapBackend.specVse`,
composing `bornTake_directory`, `bornRestartRec_renStep`, and `bornRestartRec_open`. -/
theorem bornRestartRec_bundle [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hdd : c.dd = cfg.DataDir') (hnf : cfg.UnsafeNoFsync' = false) (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γo γc : GName) (r0 : Option Nat) (i0 js js' isrc : Ino) (u : Nat) (γoB : BNames)
    (γo' γc' gic' gout' : GName) (j : w64) (Dj : Data)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := fun D => monoNatLbOwn γc' (uint.nat (metaIdx D));
    let bm : Fs.Ino → BModeF HasLC.hasLC GF := fun _ =>
      openSeedMd c γc' g.γb (some (uint.nat j)) (kbStageIC c g.γb) Out' gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
        monoNatLbOwn γf (uint.nat j) ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) js (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(ghostVar g.γv (1 : Qp).half (BornPh.run (uint.nat j) (γo', y.2, some (uint.nat j), γc')) ∗
        monoNatLbOwn γf (uint.nat j) ∗
        snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) ∗
        □ WLb (uint.nat j) ∗
        (∃ J' : Fs.Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare y.2 J')));
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(∃ (i0' : Ino) (γoB' : BNames) (D0' : Data),
        ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0', r0, γc) true) ∗
        bornInstallReceipt c L γd j ∗
        runHBAt c L γf g.γb (γo, i0', r0, γc) γoB' ∗
        recClosedAt γoB' D0');
    ⊢ dataStoreB c img eqD L g γd γf WLb -∗ bootClosed g.γb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc)) -∗
      bornMember c L γd -∗ runHBAt c L γf g.γb (γo, i0, r0, γc) γoB -∗
      bPathQ γoB.db (config.backendPathOf cfg.DataDir') srvRowShare js -∗
      imgPinB g j Dj -∗ ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      snapSaved c.γsd j -∗ dbCertS c.γ (some (uint.nat j)) Dj -∗
      snapDirInvH (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf WLb) -∗
      □ WLb (uint.nat j) -∗
      -- (I-S; WAL lead 90) the floor's witness, for the open's install (`bornRestartRec_open`)
      floorNz γf -∗
      token γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      monoNatLbOwn γc' (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 ={⊤}=∗
      ∀ (P : BParams) (W Pk : BNames → IProp GF),
        bkRecPartsQ cfg j Dj γoB (some i0) (some (1 : Qp).half) js' (fun i' => iprop(⌜i' = isrc⌝))
          srvRowShare (some (1 : Qp).half) bm Qu Qc Qr P W Pk := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc Qr
  iintro #Hs #HclB Hv #Hmem #Hrun0 Hbp #Hpin #Hlit #Hi #Hsv #HcertJ #Hdir #Hw0 #Hfnz
    Htok' Hcap' #HcapLb' #Hgic' #Hgout' Hlc1 Hlc2
  imod bornTake_directory c img eqD L γd γf WLb g γoB js $$ [Hbp] with ⟨Hbp, %R0, #HpR0, %hok0, #HR0, #Hpath0⟩
  · iframe Hs; rw [hdd]; iexact Hbp
  imodintro
  iintro %P %W %Pk
  iunfold bkRecPartsQ
  iexists js
  isplitl [Hbp]
  · rw [← hdd]; iexact Hbp
  isplitl [Hv]
  · iintro %D0' #Hrc - -
    have hdst : config.backendPathOf c.dd = child (config.snapDirOf c.dd) go!"db" := rfl
    ihave Hren := bornRestartRec_renStep c img eqD L g γd γf WLb j js i0 u (γo, i0, r0, γc) Dj γoB
        (fun i' => iprop(⌜i' = isrc⌝)) (config.snapDirOf c.dd) hdst hlive hg hu hImg
      $$ Hs Hv Hmem Hpin Hlit Hi Hsv HcertJ Hw0 []
    · iexists R0; iframe HpR0 HR0 Hpath0; ipureintro; exact hok0
    isimp only [recClosedAtM] at Hrc
    -- Strengthen `renStep`'s post with `recClosedAt γoB D0'`
    iunfold renStep at Hren
    iunfold renStep
    icases Hren with (%hnone | Hren)
    · ileft; ipureintro; exact hnone
    iright
    iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hsto, -⟩
    obtain ⟨cf, hfs⟩ := hsto.2.1
    haveI : FsNoErrAll := by
      have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
        cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
      have h1 := cf.ne; rw [hS] at h1; exact h1
    isimp only [onFs_eq, hdd, srvRowShare] at Hren
    isimp only [onFs_eq, hdd, srvRowShare]
    iintro %R %d %bs %bt %i %old %h %hd %l1 %l2 %hp #Hb Hsrc Hdst HF
    ihave Hau := Hren $$ %R %d %bs %bt %i %old %h %hd %l1 %l2 %hp Hb Hsrc Hdst HF
    iapply osAUnc_coiter (L := atCtxD L) _ _ _ _ _ $$ [] Hau
    iintro !> Hau
    ihave Hp := osAUnc_unfold (L := atCtxD L) _ _ _ _ $$ Hau
    unfold osAUncPre
    iintro Hnc
    imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
    imodintro
    iframe Hα Hnc
    isplit
    · icases Hcl with ⟨Hab, -⟩; iexact Hab
    · icases Hcl with ⟨-, Hco⟩
      iintro %o Ho
      imod Hco $$ %o Ho with ⟨Hout, Hq⟩
      imodintro
      isplitl [Hout]; · iExactEq Hout; rfl
      iintro %ho
      icases Hq $$ %ho with ⟨Hv', #Hrec, -⟩
      dsimp only [Qr]
      iexists i0, γoB, D0'
      iframe Hv' Hrec Hrun0 Hrc
  · iintro %is Hfid -
    iapply bornRestartRec_open c img eqD L cfg g γd γf WLb hW hdd hnf hImg
        γo γc r0 u γo' γc' gic' gout' j Dj is js hlive hu hg P W Pk
      $$ Hs HclB Hpin Hlit Hi HcertJ Hdir Hw0 Hfnz [] Htok' Hcap' HcapLb' Hgic' Hgout' Hlc1 Hlc2 Hfid
    iexists R0; iframe HpR0 HR0 Hpath0; ipureintro; exact hok0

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
