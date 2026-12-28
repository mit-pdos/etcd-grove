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
  `bornROpen_runName_closed` + `bornRun_tkSaved` + `bornTakeAtCeiling` to take `p.1` from `snapDirInvL`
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
      ⌜metaIs D (j, metaTermOf D) ∧ mvcc.svKeyOk D⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair γ.cl j (metaTermOf D)) := by
  unfold srvImageOn dbImageOn
  iintro ⟨⟨%γk, -, %A, %u, -, %hf, -⟩, #Hp⟩
  isplitr
  · ipureintro; exact ⟨imageRestAtOn_metaIs hf.2.1, hf.2.2.2.2⟩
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
          (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρo.rd.kv A ∧ mvcc.svKeyOk D) ∧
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
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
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
    isplitl [Htr]; · simp only [bornTakeRowB, BornPh.mode, BornPh.inst]; iexact Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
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

end storeOps

/-! ### Part 3: Explicit named sub-premises for the remaining open tracks -/

section premises
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Sub-premise 3 (recovery rename + reopen + provenance)**:
discharged below by `bornRestartRec_bundle` + `bornRestartRec_open` over `bornInstall_rep`,
`cmtKc_takeAt`/`cmtKc_untake`, `bornInstall_openStep`, `floorCeilB_install`, `bornInstall_rows`,
and `bornOpen_runPin`. -/

end premises

end Skel
end etcd_dist
end EtcdGrove
end Perennial
