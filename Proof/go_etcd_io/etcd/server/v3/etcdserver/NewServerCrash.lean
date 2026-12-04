/-
`NewServer(cfg)` on a data directory a crash left: `NewServer.wp_proofArmC`, the proof of the canonical spec's
crash arm `NewServer.specArmC` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCanonical.lean`; CS-24), and
its corollary `NewServer.wp_proofC`, the proof of `NewServer.specC` (`NewServerCrash.lean`'s spec; etcd-dist D6,
T4, 2026-11-24, `notes/etcd-dist-d6.md` §4). **WIP: one labeled `sorry`, not linked.**

Over `NewServer.specRAtK` (`NewServerRAt.lean`: the graceful restart's proof `NewServer.wp_proofRAt_keeps`,
`bootstrap`'s contract at the image, with the restart's keep), taken as a callee. Two cases on the image (`srvCrashImageAt_disk`):

* the image is a graceful one (`i ≤ σ.commit`, `bootLen ≤ i`, the stored `confState` the index's):
  **proved**. The crash image is then turned into the graceful one (the vacancy armed,
  `wal.stopImage`), and the crash contract at it, with the WAL's read facts the image carries, is the
  restart contract's instance (`bootstrapAtR_of_crash`; T7-M2, 2026-12-03: over S5's proved crash contract with its relay,
  its rows beyond the image's from the `srvCrashRows_*` WIP `sorry`s). (CS-25, 2026-12-03) This includes the
  received-snapshot window (`i < σ.b`, `snapRowB2`'s second case): the graceful image keeps the snapshot row
  in both cases and the graceful restart's proof already covers its second one (`bootstrap`'s `.snap.db`
  recovery, the contract's second case, at `j = σ.b` and the snapshot file's data); `i ≤ σ.commit` follows
  there from `σ.b ≤ σ.commit` (`walReadFacts`).
* otherwise: **`sorry` (WIP)**, one token for two cases: `σ.commit < i` or `i < bootLen` (the backend index
  inside the bootstrap batch, which may also be below the WAL's snapshot; the received-snapshot window with
  `bootLen ≤ i` is proved above). (A stored `confState` one conf change ahead, `confRowW`'s second case, is no
  longer here: T10s3b B8, `srvCrashImageAt_disk` shows it is the index's, raft's `confAt_committed`.) The case
  `σ.commit < i` (the backend ahead of the WAL's commit, which a power loss can leave): Not an instance of the graceful proof: raft restarts at the WAL's commit, below the
  backend's log `A` (`|A| = i`), and the graceful restart's construction needs `|A| ≤ σ.commit`
  throughout: `NodeStartSpecR`'s premise and `rnBootPre`'s (`bootstrappedRaft.newRaftNode.spec` at
  `.restart`), `replaySeed_facts` (the replayed terms read from the WAL's entries up to `|A|`, which
  may be past the WAL's last index), and `isRaftNode`'s restart data `rnRestartOk`
  (`snap0 ≤ |a0| ≤ commit0`), whose `|a0| ≤ commit0` the running server uses in `raftNode.start`
  (`rnRestartOk_a0_le`: the stop's image, `rnStopImage`) and in the apply thread's snapshot window
  (`rnRestartOk_winAbove`: a `Ready`'s snapshot above the backend's log). The last is false after a
  crash: a leader's snapshot at an index in `(σ.last, i]` is restorable by raft (its entry not in the
  restarted log) and the apply thread installs it (`applySnapshot` checks only `> appliedi`), so the
  backend goes back to that index. `notes/etcd-dist-d6.md` §4 (T4) has the plan.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerCanonical
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestartBranch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (CS-24, 2026-12-02) **A crash restart's raw keep is the keep row**: `srvKeepRaw` at the crash image's arm
(`ct := nodeCrashTok γ.cl id`) and relay (`srvCrashRows` at the files' area `a`, which is the opened WAL's), with the
image's snapshot keep: the relay's crash token completes the area's facts to `srvWalKeep` (`srvWalArea_keep`), its
geometry and spine are `srvKeepGeo`, and `srvKeepRowP_rowG` assembles the row. -/
theorem srvKeepRaw_crashRow (γ : SrvRaft) (id : w64) (dd : GoString) (a : WalA GF) (γrn : RNNames GF) :
    srvKeepRaw γ id (srvWalDirOf dd) (nodeCrashTok γ.cl id)
        (fun a' => iprop(⌜a' = a⌝ ∗ srvCrashRows dd a)) γrn ∗ srvSnapKeep γ id dd ⊢
      srvKeepRow γ id dd γrn := by
  iintro ⟨Hraw, Hsk⟩
  iapply srvKeepRowP_rowG γ id dd γrn
  unfold srvKeepRaw
  icases Hraw with ⟨%cid, %Hq, Hdi, Htk, Hct, Hst, Harea, %He, Hcr⟩
  subst He
  unfold srvCrashRows
  icases Hcr with ⟨Hctok, %jd, %J, %Hg, Hsp⟩
  ihave Hwk := srvWalArea_keep γrn.wal.h $$ [Harea Hctok]
  · iframe Harea Hctok
  isplitl [Hsk Hdi Htk Hct Hst Hwk]
  · unfold srvKeepRowP srvDurKeep
    iframe Hsk
    iexists γrn.walK, γrn.wal.h, cid
    iframe Hdi Htk Hct Hst Hwk
    obtain ⟨Hn, Hi, Hd, Hm⟩ := Hq
    ipureintro; exact ⟨Hn, Hi, rfl, rfl, Hd, Hm⟩
  · unfold srvKeepGeo
    iexists jd, J
    iframe Hsp
    ipureintro; exact Hg

set_option maxHeartbeats 0 in
/-- **The canonical spec's crash arm `NewServer.specArmC`** (CS-24, 2026-12-02), over the restart at one image
with its keep (`NewServer.specRAtK`). WIP, **unlinked** (no `Link` passes it). Two cases on the image
(`srvCrashImageAt_disk`): the graceful-image case is proved: `specRAtK` at the crash image's arm and relay
(`bootstrapAtR_of_crash`), its raw keep with the image's snapshot keep turned into the keep row
(`srvKeepRaw_crashRow`); the error arm keeps raft's crash token and the snapshot keep. (CS-25) That case includes the
received-snapshot window (`i < σ.b`, with `bootLen ≤ i`). `sorry`: a backend index inside the bootstrap batch
(`i < bootLen`) and the backend ahead of the WAL's commit (`σ.commit < i`) (see the file header). Retired by T10 / etcd-dist D6 (`notes/etcd-dist-d6.md` §4, T4). -/
theorem NewServer.wp_proofArmC (hRAtK : NewServer.specRAtK (GF := GF) (hG := hG))
    (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel) (D : backend.Data)
    (mb : Membership) (M : GMap Loc MemStorNamesRec) :
    NewServer.specArmC (GF := GF) (hG := hG) ρo S σ i A D mb M := by
  intro cfg U γ id ρ E₀ N Φs γn dir m HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hkcmp Hcbl
    Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc Hdirs Hlbc Hbco Hfnc
    Hdwd Hbwb HM0 HD0
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ Hpre HΦ
  iNamed Hpre
  imod srvCrashImageAt_disk γ ρo id cfg.DataDir' S σ i A D mb M ⊤ (by simp) (by simp) HM0 $$ [Himg] with
    (⟨Himg, %Hw, %Hbli, HsK⟩ | ⟨Himg, %hng⟩)
  · isplitr
    · rw [← HρRaft]; iexact Hsrl
    iexact Himg
  · have h' := hRAtK cfg U γ id ρ ρo E₀ N Φs γn dir m S σ i A D mb M (nodeCrashTok γ.cl id)
      (srvCrashRows cfg.DataDir') (fun a a' => iprop(⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)) HρRaft HrN Hrule Hnsm Hc0 Hch0
      Hlog0 Hkcmp Hcbl Hmrb Hmto Hcb Hcmp0 HNx0 Hbnd Hrb HrbN Hboot Hpfx HΦs Hfgp Hdirok HpU HfU HfC Hrnc
      Hdirs Hlbc Hbco Hfnc Hdwd Hbwb
    -- (T7-M2) the contract's premises beyond `bootstrapAtR`'s: G13 from the server's raft-log invariant, AR-10 and G7
    -- `specArmC`'s (`specC`'s); B4, G14 and G5 not yet carried by the crash image (WIP `sorry`s, `notes/etcd-crash-t7.md`
    -- § T7-M2)
    icases srvRaftLogInv_bootLen_pos _ $$ Hsrl with %Hbp
    have hpos : 0 < γ.cl.bootLen := by rw [HρRaft] at Hbp; exact Hbp
    -- (T7-M4, S6's G12c) the cluster's bootstrap log the server's, from the same invariant
    icases srvRaftLogInv_bootLen_eq _ $$ Hsrl with %Hbe
    have hBootLenEq : γ.cl.bootLen = γ.boot.length := by rw [HρRaft] at Hbe; exact Hbe
    have hB4 : σ.b = 0 → σ.base.term' = W64 0 := by
      sorry -- WIP (T7-M2): B4, the crash image's base at index 0 has term 0 (`Create`'s snapshot record)
    have hmeta : uint.nat i < σ.b → metaIs D (i, metaTermOf D) := by
      sorry -- WIP (T7-M2): G14, `imageRestAt_metaIs` of the crash image's row (`srvCrashImageAt`'s `imageRestAt`)
    have hso : storage.snapOpensOk := by
      sorry -- WIP (T7-M2): G5, the recovery's open and rename (a world premise `specC` does not carry)
    ihave #HpairC : (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) $$ []
    · sorry -- WIP (T7-M2): the image's pair row (`srvDiskImageAt`'s), not yet split off the image
    -- (T7-S1) the cluster's positive committed terms, from the server's raft-log invariant
    ihave #Htp : srvTermPos γ.cl $$ []
    · have e : γ.cl = ρ.rd.raft.raft.cl := by rw [HρRaft]
      rw [e]
      iapply srvRaftLogInv_termPos srvTermPos_of_cluster_holds
      iexact Hsrl
    ihave #HbootR := bootstrapAtR_of_crash cfg U γ id N dir σ i A D M hB4 hpos HM0 hBootLenEq Hbli hmeta HD0 hso $$ [HbootC HpairC Htp]
    · iframe HbootC HpairC Htp
    iapply h' $$ [-HΦ HsK]
    · iframe
      iframe %Hγn
      iframe %Haufit
      iframe %Hbuq
      iframe %Hdisk
      iframe %Hmmap
      iframe #
    inext
    iintro %srv %err Hq
    iapply HΦ
    dsimp only
    icases Hq with (⟨%He, Htok, Hct⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %Hq,
      Hstk, Hwb, Hbuilt, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hsk, %a, Hkr⟩)
    · ileft
      iframe Htok Hct HsK
      ipureintro; exact He
    ihave Hrow := srvKeepRaw_crashRow γ id cfg.DataDir' a γrn $$ [Hkr HsK]
    · iframe Hkr HsK
    iright
    iframe Htok
    isplitr; · ipureintro; exact He
    iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
    isplitr; · ipureintro; exact Hq
    iframe Hstk Hwb Hbuilt H1 H2 H3 H4 H5 H6 H7 H8 H9 Hsk Hrow
  · -- WIP (etcd-dist D6 T4): the image not a graceful one, `σ.commit < i` or `i < bootLen`; see the file header.
    have _hcase : σ.commit < uint.nat i ∨ uint.nat i < γ.cl.bootLen := by omega
    sorry

/-- **`NewServer(cfg)` on a crash image** (`NewServer.specC`): the crash arm `wp_proofArmC`, its keep weakened
(`NewServer.specCanon_C`). WIP, **unlinked**: it inherits `wp_proofArmC`'s `sorry`. -/
theorem NewServer.wp_proofC (hRAtK : NewServer.specRAtK (GF := GF) (hG := hG))
    (hCC : ∀ [MemStorReg GF], bootstrap.specCrashContract (GF := GF) (hG := hG)) :
    NewServer.specC (GF := GF) (hG := hG) :=
  NewServer.specCanon_C hCC (fun ρo S σ i A D mb M _ _ => NewServer.wp_proofArmC hRAtK ρo S σ i A D mb M)

/-- (CS-24) **The canonical `NewServer` spec** (`NewServer.specCanon`): the fresh arm from its proof
(`NewServer.wp_proofArmF`, `NewServer.lean`, passed as `hF`, as a `Link` would), the crash arm from
`wp_proofArmC`. WIP, **unlinked**: it inherits `wp_proofArmC`'s `sorry`. -/
theorem NewServer.wp_proofCanon (ds : DataDir) (on cmp : Bool)
    (hF : NewServer.specArmF (GF := GF) (hG := hG) on cmp)
    (hRAtK : NewServer.specRAtK (GF := GF) (hG := hG)) :
    NewServer.specCanon (GF := GF) (hG := hG) ds on cmp := by
  cases ds with
  | fresh => exact hF
  | crash ρo S σ i A D mb M => exact fun _ _ => NewServer.wp_proofArmC hRAtK ρo S σ i A D mb M

end proof

end EtcdGrove
end Perennial
