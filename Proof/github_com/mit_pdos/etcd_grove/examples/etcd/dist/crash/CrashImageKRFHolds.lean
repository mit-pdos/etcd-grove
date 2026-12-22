/- Lean-first (no Rocq counterpart).
# B4-R item 5: `srvKeepRF_crash.law` holds (2026-12-05)

The assembly of `srvKeepRF_crash.law` (`CrashImageKRF.lean`) from its steps (`notes/etcd-crash-b4r.md`, item 5): the
WAL row's crash (`srvWalRowT_crash`: the kept files `walFilesK` back at the new generation's first incarnation, at
the history `Hs` or its restart form, read-equivalent), the tree's split with the WAL area kept (`treeSplitKW`), the
backend row's next image (`bkRowK_next`: the settled and the opened phase), the snapshot directory
(`snapDir_crash_law_holds`), raft's vacancy (`nodeCrash`), the restart's facts at a fresh registry (`restartFactsK`),
the image rows (`imageRowsK`) and the snapshot row (`snapRowB2_ofK`).
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageKRF
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.storage.WalCrashRead
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK
open Iris Iris.BI Fs backend bkImage memberCrash go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ## The WAL row across a crash -/

/-- A prefix of the files' history `H` (the history `Hs` or its restart form) between `Hs`'s length and `H`'s is
`Hs` or `H`. -/
theorem restartHist_take [GooseExts] {Hs H : WalHist} (hH : H = Hs ∨ H = walRestartHist Hs) {j : Nat}
    (h1 : Hs.length ≤ j) (h2 : j ≤ H.length) : H.take j = Hs ∨ H.take j = H := by
  rcases hH with rfl | rfl
  · left; exact List.take_of_length_le h1
  · unfold walRestartHist at h2 ⊢
    split
    · rename_i hd
      simp only [hd, ite_true, List.length_append, List.length_singleton] at h2
      rcases (show j = Hs.length ∨ j = Hs.length + 1 by omega) with rfl | rfl
      · left; simp
      · right; exact List.take_of_length_le (by simp)
    · rename_i hd
      simp only [hd, Bool.false_eq_true, ite_false] at h2
      left; exact List.take_of_length_le h1

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The kept files across a crash, at the history they read** (`walFilesK_crash` at the files' synced mark
`|Hs|`): the files a crash leaves are at the new generation's first incarnation, at `Hs` or (after
`RecordSnapshotDrop`'s commit) its restart form, with the same contents `σ` and undropped. -/
theorem walFilesK_crashK (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (iw : Nat) (σ : StorContents)
    (Hs : WalHist) (dr : Bool) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗ walFilesK a id cid iw σ Hs dr ⊢
      ∃ Hs' : WalHist, ⌜Hs' = Hs ∨ Hs' = walRestartHist Hs⌝ ∗
        walFilesK { a with W := W' } id cid 0 σ Hs' false := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hk⟩
  iunfold walFilesK at Hk
  icases Hk with ⟨%d, Hd, Hn, #Hsy, %hf⟩
  obtain ⟨⟨hH, hr, hcl, hmono, hidx, hmd, hsz, hes, hsp⟩, -, hpur⟩ := hf
  icases walFilesK_crash a W' iw d Hs.length id cid hmd hsz hes hpur $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hw⟩
  · iframe Hcs Hd Hsy Hn
  have hH' : walSrvHist d.H = Hs ∨ walSrvHist d.H = walRestartHist Hs := by
    cases dr <;> simp_all
  have hlen : j ≤ (walSrvHist d.H).length := by simpa [walSrvHist] using hj.2
  have hmono' : walCommitMono ((walSrvHist d.H).take j) := walCommitMono_take (hH ▸ hmono) j
  have hidx' : walIdxLe (2 ^ 61 - 1) ((walSrvHist d.H).take j) := walIdxLe_take (hH ▸ hidx) j
  have hsp' : SnapPos ((walSrvHist d.H).take j) := SnapPos_take j (hH ▸ hsp)
  have hrd : walRead Hs = some σ ∧ walCommitLe Hs := by
    cases dr
    · simp only [Bool.false_eq_true, ite_false] at hr hcl; exact ⟨hr, hcl⟩
    · simp only [ite_true] at hr hcl
      exact ⟨walRead_restartHist Hs ▸ hr, (walCommitLe_restartHist Hs).1 hcl⟩
  iexists (walSrvHist d.H).take j
  rcases restartHist_take hH' hj.1 hlen with ht | ht
  · isplitr; · ipureintro; rw [ht]; exact .inl rfl
    iapply Hw
    ipureintro
    exact ⟨by rw [ht]; exact hrd.1, by rw [ht]; exact hrd.2, hmono', hidx', hsp'⟩
  · isplitr; · ipureintro; rw [ht]; exact hH'
    iapply Hw
    ipureintro
    exact ⟨by rw [ht, hH]; exact hr, by rw [ht, hH]; exact hcl, hmono', hidx', hsp'⟩

/-- **The open WAL's history across a crash** (the `.handle` phase): the open WAL at the files' incarnation `iw`
(`wal.Open` keeps it), its history `walRestartHist Hs` synced to its end and reading to `σ` (the row's facts, ledger
2026-12-05, "the WAL row's `.handle` arm keeps the files' synced mark and read facts"): a crash leaves the whole
history (the mark is its length), as the kept files at the new generation's first incarnation, undropped. -/
theorem walHandleK_crash (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (iw : Nat) (σ : StorContents)
    (Hs : WalHist) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      (∃ h : WalH GF, ⌜h.toWalA = a ∧ h.γ.inc = iw ∧ h.md = walMetaEnc id cid⌝ ∗
        walHistH h (walRestartHist Hs) true) ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       WalFs.walSyncedLb a.dir iw (walRestartHist Hs).length) ∗
      ⌜walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧ walIdxLe (2 ^ 61 - 1) Hs ∧ SnapPos Hs⌝ ⊢
      ∃ Hs' : WalHist, ⌜Hs' = Hs ∨ Hs' = walRestartHist Hs⌝ ∗
        walFilesK { a with W := W' } id cid 0 σ Hs' false := by
  iintro ⟨Hcs, ⟨%h, ⟨%ha, %hinc, %hmd⟩, Hh⟩, #Hsy, %hf⟩
  obtain ⟨hr, hcl, hmono, hidx, hsp⟩ := hf
  rcases h with ⟨a', inj, w, γ, md, γh⟩
  simp only at ha hinc hmd
  subst ha hinc hmd
  letI := a'.ext; letI := a'.semOk; letI := a'.has
  iunfold walHistH at Hh
  icases Hh with ⟨%d, Hd, -, Hn, %hf2⟩
  obtain ⟨hm, hsz, hes, hH, -, hpur⟩ := hf2
  icases walFilesK_crash a' W' γ.inc d (walRestartHist Hs).length id cid hm hsz (hes rfl) hpur
      $$ [Hcs Hd Hsy Hn] with ⟨-, %j, %hj, Hw⟩
  · iframe Hcs Hd Hsy Hn
  have ht : (walSrvHist d.H).take j = walRestartHist Hs := by
    rw [hH]; exact List.take_of_length_le hj.1
  iexists (walSrvHist d.H).take j
  isplitr; · ipureintro; rw [ht]; exact .inr rfl
  iapply Hw
  ipureintro
  rw [ht]
  exact ⟨by rw [walRead_restartHist]; exact hr, (walCommitLe_restartHist Hs).2 hcl,
    walCommitMono_restartHist hmono, walIdxLe_restartHist.2 hidx, SnapPos_restartHist hsp⟩

/-- **The WAL row across a crash** (both phases): its crash token now (`treeSplitKW` takes it), and, given the WAL's
new generation `W'` (`walCrashWal`), the kept files at `W'`'s first incarnation, at `Hs` or its restart form. -/
theorem srvWalRowT_crash (id : w64) (B : SrvRowsB GF) (w : WalPh) :
    srvWalRowT id B w ⊢
      (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; WalFs.walCrashTok (W := B.a.W)) ∗
      ∀ W' : WalFs.WalGS GF, (letI := B.a.ext; letI := B.a.semOk; letI := B.a.has; WalFs.walCrashWal B.a.W W') -∗
        ∃ Hs' : WalHist, ⌜Hs' = B.Hs ∨ Hs' = walRestartHist B.Hs⌝ ∗
          walFilesK { B.a with W := W' } id B.cid 0 B.σ Hs' false := by
  cases w with
  | files dr =>
    simp only [srvWalRowT]
    iintro ⟨Hf, Ht, -⟩
    iframe Ht
    iintro %W' Hcs
    iapply walFilesK_crashK B.a W' id B.cid B.iw B.σ B.Hs dr
    iframe Hcs Hf
  | handle =>
    simp only [srvWalRowT]
    iintro ⟨⟨%h, -, Hh, %hh⟩, #Hsy, %hf, Ht⟩
    iframe Ht
    iintro %W' Hcs
    iapply walHandleK_crash B.a W' id B.cid B.iw B.σ B.Hs
    iframe Hcs Hsy
    isplitl [Hh]
    · iexists h; iframe Hh; ipureintro; exact hh
    ipureintro; exact hf

/-- The backend row's file system and the old generation's shared mode (every phase whose row is not `False`). -/
theorem srvBkRow_shared (B : SrvRowsB GF) (KT KP : IProp GF) (KB : GName → Data → Data → IProp GF) (b : BkPh) :
    srvBkRowT B KT KB b ∗ □ srvBkRowP B KP KB b ⊢
      srvBkRowT B KT KB b ∗ ⌜∃ c, theFs GF = some c⌝ ∗ onFs (osSharedInv B.a.R) := by
  cases b with
  | settled =>
    simp only [srvBkRowT, srvBkRowP]
    iintro ⟨⟨%hfs, H1, H2, H3, H4, H5, H6, H7, H8⟩, #Hsh, -⟩
    iframe H1 H2 H3 H4 H5 H6 H7 H8 Hsh
    ipureintro; exact ⟨hfs, hfs⟩
  | open0 =>
    simp only [srvBkRowT, srvBkRowP]
    iintro ⟨⟨%hfs, H1, H2, H3, H4, H5, H6⟩, #Hsh, -⟩
    iframe H1 H2 H3 H4 H5 H6 Hsh
    ipureintro; exact ⟨hfs, hfs⟩
  | stopped =>
    simp only [srvBkRowT, srvBkRowP]
    iintro ⟨⟨%hfs, H1, H2, H3, H4, H5, H6⟩, #Hsh, -⟩
    iframe H1 H2 H3 H4 H5 H6 Hsh
    ipureintro; exact ⟨hfs, hfs⟩
  | renamed j =>
    simp only [srvBkRowT, srvBkRowP]
    iintro ⟨⟨%hfs, H1, H2, H3⟩, #Hsh⟩
    iframe H1 H2 H3 Hsh
    ipureintro; exact ⟨hfs, hfs⟩
  | open1 j =>
    simp only [srvBkRowT, srvBkRowP]
    iintro ⟨⟨%hfs, H1, H2, H3, H4, H5⟩, #Hsh, -⟩
    iframe H1 H2 H3 H4 H5 Hsh
    ipureintro; exact ⟨hfs, hfs⟩

/-- An image's pure facts. -/
theorem bkImg_pure (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : Data) (m : Membership) :
    bkImg (GF := GF) γ ρ i A D m ⊢ ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A) ∧ mvcc.svKeyOk D) ∧ bkTermRow A D⌝ := by
  unfold bkImg
  iintro ⟨-, %h, -, -, -⟩
  ipureintro; exact h

/-- The crash image's WAL contents are a read's (kept). -/
theorem crashImageR_facts (cl : Cluster) (S : RaftState) (σ : StorContents) :
    wal.crashImageR (GF := GF) cl S σ ⊢ wal.crashImageR cl S σ ∗ ⌜walReadFacts σ⌝ := by
  unfold wal.crashImageR
  iintro ⟨%h, H1, H2⟩
  iframe H1 H2
  ipureintro; exact ⟨h, h.2⟩


end rows

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [Hi : HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The crash rest at the program's file-system instances is the crash rest at a WAL area's (the same, by
`HasExt.sem_eq`). -/
theorem crashRest_walA (a : WalA GF) (h : a.ext = Sf) (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF)
    (D : List Ino) (tt : Bool) (V' : Hist) :
    crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ⊢
      (letI := a.ext; letI := a.semOk; letI := a.has
       crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V') := by
  cases a
  simp only at h
  subst h
  exact .rfl

/-- `osInv` at the program's file-system instances is `osInv` at a WAL area's. -/
theorem osInv_walA (a : WalA GF) (h : a.ext = Sf) (L : GooseLocalGS GF) :
    osInv (L := L) ⊢ (letI := a.ext; letI := a.semOk; letI := a.has; osInv (L := L)) := by
  cases a
  simp only at h
  subst h
  exact .rfl

/-- **The backend row's next image, settled** (`bkRowNext_law_holds`'s closed arm, at the slot's settled row, and
with the file the crashed tree names `db`). -/
theorem bkRowK_next_settled (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop)
    (γ : SrvRaft) (B : SrvRowsB GF) (R' : Roots) (tt : Bool) (Dx : List Ino)
    (hDx : ∀ i, V'.now.entry B.J go!"db" = some (.file i) → i ∉ Dx) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
    ⊢ srvBkRowT B (srvKBC B.γm B.γf B.γq B.γpf B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) .settled -∗
      srvBkRowP B (bkPayload γ B.ρo B.Dn B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) .settled -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' -∗
      (∀ i' : Ino, ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ -∗
        bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i') ={⊤}=∗
      ∃ (i' : Ino) (D' : Data), ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ ∗
        bkImgRow (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i' D' ∗
        srvKBW (hG := ⟨G, etcd_dist.atCtx L'⟩) γ B.ρo B.γm B.γf D' D' ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i' :: Dx) tt V' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro HT HP Hrest Hnm
  icases srvBkRow_settled B _ _ (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) $$ [HT HP] with ⟨Hrow, HKC, HKP, -, -, -, -, -⟩
  · iframe HT HP
  ihave HK := srvKBW_split γ B.ρo B.γm B.γf B.γq B.γpf B.Dn $$ [HKP HKC]
  · iframe HKP HKC
  iunfold bkImgRowQ at Hrow
  icases Hrow with ⟨%hfs, Hf0, Hdn⟩
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  isimp only [backend.onFs_some hfs', bkNameFQ] at Hf0 Hdn
  icases Hdn with ⟨#Hsh, %h, Hn, #Hnc⟩
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' B.a.R B.J go!"db" (DFrac.own srvRowShare) h
      (durNamed B.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, -⟩
  unfold durNamed at hdb
  icases bbolt.fileHoldsMDurC_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') Dx tt V' B.i0 (hDx _ hdb)
      ⟨B.J, go!"db", hdb⟩ B.Dn $$ Hrest Hf0 with ⟨Hf', Hrest⟩
  ispecialize Hnm $$ %B.i0 %hdb
  imodintro
  iexists B.i0, B.Dn
  isplitr; · ipureintro; exact hdb
  isplitl [Hf' Hnm]
  · iunfold bkImgRow
    isimp only [backend.onFs_some hfs']
    isplitr
    · ipureintro; exact ⟨_, hfs'⟩
    isplitl [Hf']
    · iexact Hf'
    iexact Hnm
  isplitl [HK]
  · iapply (srvKBW_ctx L L' γ B.ρo B.γm B.γf B.Dn B.Dn)
    iexact HK
  iexact Hrest

/-- **The backend row's next image, from the open row** (`bkRowNext_law_holds`'s opened arm at the floored payload
`srvKBWF`, read as `srvKBW` at the data the crash leaves): the rows `.open0` (`srvBkRow_open0`) and `.stopped`
(`srvBkRow_stopped`), at the old file `B.i0` and data `B.Dn`, and `.open1` (`srvBkRow_open1`), at the snapshot's
`B.is` and `B.Ds`; their claim on `db` is the share `½` ((F)); the crash leaves it in the old generation. -/
theorem bkRowK_next_rec (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (γ : SrvRaft) (B : SrvRowsB GF) (γr : GName) (i0 : Ino) (D0 : Data) (R' : Roots) (tt : Bool) (Dx : List Ino)
    (hDx : ∀ i, V'.now.entry B.J go!"db" = some (.file i) → i ∉ Dx) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
    ⊢ bkOpenRow B.a.R B.J i0 D0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf γr B.Dn) -∗ srvLive γr -∗
      crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' -∗
      (∀ i' : Ino, ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ -∗
        bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i') ={⊤}=∗
      ∃ (i' : Ino) (D' : Data), ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ ∗
        bkImgRow (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i' D' ∗
        srvKBW (hG := ⟨G, etcd_dist.atCtx L'⟩) γ B.ρo B.γm B.γf D' D' ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i' :: Dx) tt V' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hrow Hv #Hcr Hrest Hnm
  ihave %hfs : ⌜∃ c, theFs GF = some c⌝ $$ [Hrow]
  · iunfold bkOpenRow at Hrow
    icases Hrow with ⟨%hfs, -⟩
    ipureintro; exact hfs
  imod bkOpenRow_crash L L' V' Q hQ B.a.R B.J i0 D0 _ Dx hDx $$ Hrow Hcr Hrest
    with ⟨%hdb, ⟨%D', %Dl, %Dn, %hD', Hf', HK⟩, Hrest, -, -⟩
  icases srvKBWF_notRetired (hG := ⟨G, etcd_dist.atCtx L⟩) γ B.ρo B.γm B.γf B.γq B.γpf γr B.Dn Dl Dn $$ [HK Hv] with ⟨HK, -⟩
  · iframe HK Hv
  ihave HK := srvKBW_at (hG := ⟨G, etcd_dist.atCtx L⟩) γ B.ρo B.γm B.γf Dl Dn D' hD' $$ HK
  -- (#88 B7) a crash in `init` leaves the empty data, which no image is (`bkImgAny_not_fresh`)
  unfold bbolt.fileHoldsMDurCI
  icases Hf' with (Hf' | ⟨%h0, -⟩)
  rotate_left
  · iexfalso
    unfold srvKBW bkPayload
    icases HK with ⟨⟨#Hi, -⟩, -⟩
    iapply bkImgAny_not_fresh (hG := ⟨G, etcd_dist.atCtx L⟩) γ B.ρo D' (Or.inl h0) $$ Hi
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  ispecialize Hnm $$ %i0 %hdb
  imodintro
  iexists i0, D'
  isplitr; · ipureintro; exact hdb
  isplitl [Hf' Hnm]
  · iunfold bkImgRow
    isimp only [backend.onFs_some hfs']
    isplitr
    · ipureintro; exact ⟨_, hfs'⟩
    isplitl [Hf']
    · iexact Hf'
    iexact Hnm
  isplitl [HK]
  · iapply (srvKBW_ctx L L' γ B.ρo B.γm B.γf D' D')
    iexact HK
  iexact Hrest

/-- **The backend row's next image, renamed** (`bkRowNext_law_holds`'s renamed arm at the floored payload
`srvKBWF`): `bkRenRow_crash` gives the file `i'` the crashed tree names `db` (the old `B.i0`, or the snapshot's `B.is`
with its data `B.Ds`), its data `D'`, one of the payload's two images (`D' = Ka ∨ D' = Kb`), and the payload
`srvKBWF … Ka Kb`, read as `srvKBW` at `D'` (`srvKBWF_srvKBW`, `srvKBW_at`). -/
theorem bkRowK_next_ren (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop)
    (γ : SrvRaft) (B : SrvRowsB GF) (γr : GName) (j : w64) (is : Ino) (Ds : Data) (R' : Roots) (tt : Bool) (Dx : List Ino)
    (hDx : ∀ i, V'.now.entry B.J go!"db" = some (.file i) → i ∉ Dx) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
    ⊢ bkRenRow B.a.R B.J B.i0 is j Ds (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf γr B.Dn) -∗ srvLive γr -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' -∗
      (∀ i' : Ino, ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ -∗
        bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i') ={⊤}=∗
      ∃ (i' : Ino) (D' : Data), ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ ∗
        bkImgRow (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i' D' ∗
        srvKBW (hG := ⟨G, etcd_dist.atCtx L'⟩) γ B.ρo B.γm B.γf D' D' ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i' :: Dx) tt V' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hrow Hv Hrest Hnm
  ihave %hfs : ⌜∃ c, theFs GF = some c⌝ $$ [Hrow]
  · iunfold bkRenRow at Hrow
    icases Hrow with ⟨%hfs, -⟩
    ipureintro; exact hfs
  imod bkRenRow_crash L L' V' Q B.a.R B.J B.i0 is j Ds _ Dx hDx $$ Hrow Hrest
    with ⟨%i', %D', %Ka, %Kb, %hp, Hf', HK, Hrest, -, -⟩
  obtain ⟨hdb, -, hD'⟩ := hp
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  ispecialize Hnm $$ %i' %hdb
  imodintro
  iexists i', D'
  isplitr; · ipureintro; exact hdb
  isplitl [Hf' Hnm]
  · iunfold bkImgRow
    isimp only [backend.onFs_some hfs']
    isplitr
    · ipureintro; exact ⟨_, hfs'⟩
    isplitl [Hf']
    · iexact Hf'
    iexact Hnm
  isplitl [HK Hv]
  · icases srvKBWF_notRetired (hG := ⟨G, etcd_dist.atCtx L⟩) γ B.ρo B.γm B.γf B.γq B.γpf γr B.Dn Ka Kb $$ [HK Hv] with ⟨HK, -⟩
    · iframe HK Hv
    iapply (srvKBW_ctx L L' γ B.ρo B.γm B.γf D' D')
    iapply (srvKBW_at (hG := ⟨G, etcd_dist.atCtx L⟩) γ B.ρo B.γm B.γf Ka Kb D' hD')
    iexact HK
  iexact Hrest

/-- **The backend row's next image** (`bkRowNext.law`'s, at the slot's rows, phase by phase; with the file the
crashed tree names `db`): the settled phase, `.open0`, `.stopped` and `.open1` through the open row
(`bkRowK_next_rec`), `.renamed` through the renamed row (`bkRowK_next_ren`). -/
theorem bkRowK_next (L L' : GooseLocalGS GF) (V' : Hist) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (γ : SrvRaft) (B : SrvRowsB GF) (b : BkPh) (R' : Roots) (tt : Bool) (Dx : List Ino)
    (hDx : ∀ i, V'.now.entry B.J go!"db" = some (.file i) → i ∉ Dx) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
    ⊢ srvBkRowT B (srvKBC B.γm B.γf B.γq B.γpf B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) b -∗
      srvBkRowP B (bkPayload γ B.ρo B.Dn B.Dn) (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) b -∗
      crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) Dx tt V' -∗
      (∀ i' : Ino, ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ -∗
        bkNameF (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i') ={⊤}=∗
      ∃ (i' : Ino) (D' : Data), ⌜V'.now.entry B.J go!"db" = some (.file i')⌝ ∗
        bkImgRow (hG := ⟨G, etcd_dist.atCtx L'⟩) R' B.J i' D' ∗
        srvKBW (hG := ⟨G, etcd_dist.atCtx L'⟩) γ B.ρo B.γm B.γf D' D' ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) (i' :: Dx) tt V' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  cases b with
  | settled =>
    iintro HT HP - Hrest Hnm
    iapply bkRowK_next_settled L L' V' Q γ B R' tt Dx hDx $$ HT HP Hrest Hnm
  | open0 =>
    iintro HT HP Hcr Hrest Hnm
    ihave Hrow := srvBkRow_open0 B _ _ (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) $$ [HT HP]
    · iframe HT HP
    icases Hrow with ⟨Hrow, Hv, -⟩
    iapply bkRowK_next_rec L L' V' Q hQ γ B B.γr B.i0 B.Dn R' tt Dx hDx $$ Hrow Hv Hcr Hrest Hnm
  | stopped =>
    iintro HT HP Hcr Hrest Hnm
    ihave Hrow := srvBkRow_stopped B _ _ (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) $$ [HT HP]
    · iframe HT HP
    icases Hrow with ⟨Hrow, Hv, -⟩
    iapply bkRowK_next_rec L L' V' Q hQ γ B B.γr B.i0 B.Dn R' tt Dx hDx $$ Hrow Hv Hcr Hrest Hnm
  | renamed j =>
    iintro HT HP - Hrest Hnm
    ihave Hrow := srvBkRow_renamed B _ _ (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) j $$ [HT HP]
    · iframe HT HP
    icases Hrow with ⟨%is, %Ds, -, Hrow, -, Hv⟩
    iapply bkRowK_next_ren L L' V' Q γ B B.γr1 j is Ds R' tt Dx hDx $$ Hrow Hv Hrest Hnm
  | open1 j =>
    iintro HT HP Hcr Hrest Hnm
    ihave Hrow := srvBkRow_open1 B _ _ (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) j $$ [HT HP]
    · iframe HT HP
    icases Hrow with ⟨%is, %Ds, -, Hrow, Hv⟩
    iapply bkRowK_next_rec L L' V' Q hQ γ B B.γr1 is Ds R' tt Dx hDx $$ Hrow Hv Hcr Hrest Hnm

/-- **`srvKeepRF_crash.law` holds** (B4-R item 5; `notes/etcd-crash-b4r.md`): the backend row's file system and the
old generation's shared mode (`srvBkRow_shared`), the old tree's spine to the snapshot directory
(`osSpineDur_crash`), the WAL row's crash token, the tree split with the WAL area kept (`treeSplitKW`), the WAL row's
files at the new generation (`srvWalRowT_crash`), the backend row's next image (`bkRowK_next`), the snapshot directory
(`snapDir_crash_law_holds`, the law's credit), the restart's facts at a fresh registry (`restartFactsK`), raft's
vacancy (`nodeCrash`), the image rows (`imageRowsK`) and the snapshot row (`snapRowB2_ofK`), assembled into
`srvCrashImageAtK` at the WAL's new generation `W'`. -/
theorem srvKeepRF_crash_law_holds (Q : OsState → OsState → Prop) : srvKeepRF_crash.law (GF := GF) Q := by
  intro hQ hA1 L L' V' γ id dd Sr kr γp B ob hL hL'
  have hext : B.a.ext = Sf := B.a.has.sem_eq.symm.trans Hf.sem_eq
  iintro Hk Hlc #Hcr Hrest Hic Hosi
  ihave HrestA := crashRest_walA B.a hext Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' $$ Hrest
  ihave #HosiA := osInv_walA B.a hext (etcd_dist.atCtx L') $$ Hosi
  letI := B.a.ext; letI := B.a.semOk; letI := B.a.has
  iunfold srvKeepRF at Hk
  icases Hk with ⟨%o, %hob, -, HT, #HP, HR⟩
  iunfold srvRowsT at HT
  icases HT with ⟨HW, HB⟩
  iunfold srvRowsP at HP
  icases HP with ⟨#HWP, #HBP⟩
  iunfold srvWalRowP at HWP
  icases HWP with ⟨#Hao, #Hsp⟩
  iunfold srvSpineRow at Hsp
  icases Hsp with ⟨%jd, %hsp, #Hspd⟩
  iunfold srvKeepRest at HR
  icases HR with ⟨%γd', %i, %A, %m, %hkr, HrS, ⟨%x, Hct⟩, Hsnap, %hρ, HA, Hconf, HcI, Hrf, Hsd, %hgeo, %hwa, Hdg⟩
  obtain ⟨hsl, hkey⟩ := hkr
  obtain ⟨hdR, hrR, hrne, hunder⟩ := hsp
  obtain ⟨hsd, hfit⟩ := hgeo
  obtain ⟨hdir, hfacts⟩ := hwa
  -- the backend's file system, at the WAL area's instances, and the old generation's shared mode
  icases srvBkRow_shared (hG := ⟨G, etcd_dist.atCtx L⟩) B _ _ _ o.b $$ [HB HBP] with ⟨HB, %hfs, Hsh⟩
  · iframe HB HBP
  obtain ⟨c, -⟩ := hfs
  have hcS : c.S = B.a.ext := c.has.sem_eq.symm.trans B.a.has.sem_eq
  have hne : @FsNoErrAll B.a.ext := hcS ▸ c.ne
  have hfsA := backend.theFs_eq GF (S := B.a.ext) (ok := B.a.semOk) (has := B.a.has) (ne := hne)
  isimp only [backend.onFs_some hfsA] at Hsh
  icases Hsh with #Hsh
  -- the old tree: the roots, the spine to the snapshot directory
  imod osSharedInv_rootsOk (L := etcd_dist.atCtx L) B.a.R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod osSpineDur_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' B.a.R ⊤ (by simp)
      [go!"member", go!"snap"] jd B.J $$ Hsh HrestA Hspd with ⟨%hw, HrestA⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hw
  -- the tree split, with the WAL area kept
  icases srvWalRowT_crash (hG := ⟨G, etcd_dist.atCtx L⟩) id B o.w $$ HW with ⟨Hwt, Hwc⟩
  imod treeSplitKW L L' B.a Q hQ V' [] (by simp) hrR dd (config.snapDirOf dd) jd jm B.J hdR
      (fun h => hrne h.symm) hsd h1 h2 hfit ⊤ (by simp) (by simp) $$ Hao Hwt Hcr HosiA HrestA
    with ⟨%W', %D', Hcw, Hunl, Hct', #Hao', Hres', -, #Hsh', Hcp, %htw, Hslots, ⟨%q', %qc', Hp', Hcs', Hex⟩,
      #Hspd', Hnm, Hrest⟩
  obtain ⟨-, hwf, hV2, hD'⟩ := htw
  -- the WAL row's files at the new generation
  ispecialize Hwc $$ %W' Hcw
  icases Hwc with ⟨%Hs', %hHs', Hfk⟩
  -- the backend row's next image
  have hDx : ∀ i, V'.now.entry B.J go!"db" = some (.file i) → i ∉ D' ++ [] := by
    intro i hi hm
    rw [List.append_nil] at hm
    exact notInArea hwf h1 h2 hrR hi (hD' i hm)
  imod bkRowK_next L L' V' Q hA1 γ B o.b B.a.R true (D' ++ []) hDx $$ HB HBP Hcr Hrest Hnm
    with ⟨%i', %D2, %hdb, Hbi, HK, Hrest⟩
  -- the snapshot directory
  ihave #Hpd : osPathDur (hG := ⟨G, etcd_dist.atCtx L⟩) B.a.R (config.snapDirOf dd) B.J $$ []
  · iunfold osPathDur
    iexists dd, jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hdR, ?_, hsd⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hspd
  imod osPathDur_lookup Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') (i' :: (D' ++ [])) true V' B.a.R ⊤ (by simp)
      _ B.J $$ Hsh Hrest Hpd with ⟨%hJ, Hrest⟩
  ihave #Hkr := snapDirKeptR_of (etcd_dist.atCtx L) B.a.R V' _ B.J hJ $$ Hpd
  ihave #Hkf : snapCrash.snapDirKeptF (hG := ⟨G, etcd_dist.atCtx L⟩) B.a.R V' (config.snapDirOf dd) $$ []
  · iunfold snapCrash.snapDirKeptF; iunfold snapDirKeptR at Hkr; iexact Hkr
  have hD : ∀ y ∈ i' :: (D' ++ []), ∀ j, V'.now.entry B.J (snap.snapDBName j) ≠ some (.file y) := by
    intro y hy j hyj
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨-, hn⟩ := hwf.2.2.2.2 B.J _ B.J _ _ hyj hdb
      have hl := congrArg List.length hn
      rw [bootSnap.snapDBName_length] at hl
      simp at hl
    · rw [List.append_nil] at hy
      exact notInArea hwf h1 h2 hrR hyj (hD' y hy)
  have hDt : ∀ y ∈ i' :: (D' ++ []), V'.now.entry B.J go!".touch" ≠ some (.file y) := by
    intro y hy hyj
    rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨-, hn⟩ := hwf.2.2.2.2 B.J _ B.J _ _ hyj hdb
      have hl := congrArg List.length hn
      simp at hl
    · rw [List.append_nil] at hy
      exact notInArea hwf h1 h2 hrR hyj (hD' y hy)
  have hlaw := snapCrash.snapDir_crash_law_holds (GF := GF) L L' _ _ Q true V' (i' :: (D' ++ [])) B.a.R B.J
    (config.snapDirOf dd) γd' (srvImageM (hG := ⟨G, etcd_dist.atCtx L⟩) γ)
    (srvImageM (hG := ⟨G, etcd_dist.atCtx L'⟩) γ)
    (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) hfsA hfsA hV2 hJ hD hDt
  have hslot : ∀ j, snapCrash.snapSlot (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) B.J V' j =
      snapCrash.snapSlotF (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) B.J V' j :=
    fun j => backend.onFs_some hfsA _
  have hkept : snapCrash.snapDirKept (hG := ⟨G, etcd_dist.atCtx L⟩) B.a.R V' (config.snapDirOf dd) =
      snapCrash.snapDirKeptF (hG := ⟨G, etcd_dist.atCtx L⟩) B.a.R V' (config.snapDirOf dd) :=
    backend.onFs_some hfsA _
  simp only [hslot, hkept] at hlaw
  ihave #Hrm : iprop(□ ∀ j : w64, monoNatLbOwn (GF := GF) B.γm (uint.nat j + 1) -∗
      monoNatLbOwn B.γm (uint.nat j + 1)) $$ []
  · imodintro; iintro %j Hj; iexact Hj
  ihave #Himgg : iprop(□ ∀ (j : w64) (Dt : backend.Data), srvImageM (hG := ⟨G, etcd_dist.atCtx L⟩) γ j Dt -∗
      srvImageM (hG := ⟨G, etcd_dist.atCtx L'⟩) γ j Dt) $$ []
  · imodintro; iintro %j %Dt Hj
    iapply (srvImageM_gen G (etcd_dist.atCtx L) (etcd_dist.atCtx L') γ j Dt)
    iexact Hj
  -- (B4R-W9, route (3)) half the snapshot directory's path and call shares go to the image's directory side of the
  -- backend's path (`nameDirF`), the other half to `snapDirOwnRaw`
  have hps := osPathS_frac (L := etcd_dist.atCtx L') B.a.R (config.snapDirOf dd) q'.half q'.half B.J
  rw [Qp.half_add_half] at hps
  icases hps.1 $$ Hp' with ⟨Hp', Hpb⟩
  have hcs := osCallPerm_split (L := etcd_dist.atCtx L') (callKey B.a.R (config.snapDirOf dd)) qc'.half qc'.half
  rw [Qp.half_add_half] at hcs
  icases hcs.1 $$ Hcs' with ⟨Hcs', Hcb⟩
  ihave Hnd : backend.onFs (nameDirF (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.backendPathOf dd) B.J go!"db") $$
      [Hpb Hcb]
  · rw [backend.onFs_some hfsA]
    iunfold nameDirF
    iexists B.a.R, config.snapDirOf dd, DFrac.own q'.half, qc'.half
    isplitr
    · ipureintro
      exact ⟨bootSnap.backendPathOf_child _, by unfold NameOk; decide,
        bkImage.pathFits_backendPathOf_of_snapDB hfit⟩
    isplitr; · iexact HosiA
    isplitr; · iexact Hsh'
    iframe Hpb Hcb
  ihave Hown : snap.snapDirOwnRaw (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) B.J V' $$ [Hp' Hcs' Hex]
  · iunfold snap.snapDirOwnRaw
    rw [backend.onFs_some hfsA]
    iexists B.a.R, q'.half, qc'.half
    isplitr; · iexact HosiA
    isplitr; · iexact Hsh'
    iframe Hp' Hcs' Hex
  ihave Hsnap := snapCrash.keepInput_keepR (etcd_dist.atCtx L) _ _ _ _ $$ Hsnap
  imod hlaw $$ Hlc Hsnap Hcr Hrm Himgg Hkf [Hrest] Hown Hslots with ⟨%Dk, Hsnap', Hspre, -⟩
  · isplitr
    · iexact Hsh
    · iexact Hrest
  -- raft: the restart's facts at a fresh registry, the vacancy
  imod restartFactsK L L' γ B.ρo id $$ Hrf Hic with ⟨%r, %hρ0, #Hcl, Hrf', Hreg⟩
  letI : CrashGS GF := (etcd_dist.atCtx L).goose_crashGS
  imod nodeCrash (GF := GF) γ.cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Hct with Hvac
  -- the image at the data the crash left
  iunfold srvKBW at HK
  icases HK with ⟨HP2, ⟨%c, Hauth, %hc⟩, ⟨%f, Hfa, %hf⟩⟩
  iunfold bkPayload at HP2
  icases HP2 with ⟨#Himg, -⟩
  iunfold bkImgAny at Himg
  icases Himg with ⟨%i2, %A2, %m2, #Hi⟩
  ihave %hp := bkImg_pure (hG := ⟨G, etcd_dist.atCtx L'⟩) γ B.ρo i2 A2 D2 m2 $$ Hi
  have hidx : metaIdxOf D2 = i2 := metaIdxOf_encMeta (bkImgRest_ci hp.2.1)
  rw [hidx] at hc hf
  icases crashImageR_facts (hG := ⟨G, etcd_dist.atCtx L⟩) γ.cl Sr B.σ $$ HcI with ⟨HcI, %hrf⟩
  ihave Hrow2 := snapRowB2_ofK L L' γ dd B.σ i2 γd' B.γf c f hc.1 hf.1 hrf $$ Hsd Hfa
  ihave Hrows := imageRowsK (hG := ⟨G, etcd_dist.atCtx L'⟩) γ B.ρo r i2 A2 D2 m2 hρ0.1 hρ0.2 $$ Hi
  icases Hrows with ⟨%hr1, #HA2, %hr2, Hmv, #Hpair, #Hconf2, Hcw2⟩
  -- the WAL area at the new generation
  have hdirk : callKey B.a.R B.a.dir = callKey B.a.R B.a.r := by
    rw [callKey_eq hRok hrR hunder, callKey_eq hRok hrR (.inl rfl)]
  have hsplit := osCallPerm_split (L := etcd_dist.atCtx L') (callKey B.a.R B.a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hsplit
  icases hsplit.1 $$ Hcp with ⟨Hc1, Hc2⟩
  imod osPathS_root (L := etcd_dist.atCtx L') B.a.R B.a.r B.a.jr (DFrac.own 1) hrR (E := ⊤) (by simp) $$ Hsh'
    with Hpr
  imodintro
  iexists B.ρo, B.γm, B.Dn, r
  isplitr; · ipureintro; exact hkey ob
  isplitl [Hrf']; · iexact Hrf'
  iunfold srvCrashImageK
  iexists Sr, B.σ, i2, A2, D2, m2, ∅
  iunfold srvCrashImageAtK
  isplitl [Hvac]; · iexact Hvac
  isplitl [HrS]; · iexact HrS
  isplitr; · ipureintro; exact hr1
  isplitr; · iexact HA2
  isplitr; · ipureintro; exact hr2
  isplitl [Hmv]; · iexact Hmv
  isplitr; · iexact Hpair
  isplitr; · iexact Hconf2
  isplitl [Hcw2]; · iexact Hcw2
  isplitl [HcI]
  · iapply (show wal.crashImageR (hG := ⟨G, etcd_dist.atCtx L⟩) γ.cl Sr B.σ ⊢
      wal.crashImageR (hG := ⟨G, etcd_dist.atCtx L'⟩) ({ γ with reg := r } : SrvRaft).cl Sr B.σ from .rfl)
    iexact HcI
  isplitl [Hreg]
  · iapply (show ghostMapAuth (GF := GF) r 1 (∅ : GMap Loc MemStorNamesRec) ⊢
      (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L'⟩; letI : MemStorReg GF := ⟨({ γ with reg := r } : SrvRaft).reg⟩; memStorRegAuth ∅) from .rfl)
    iexact Hreg
  isplitl [Hfk Hct' Hunl Hc1 Hc2 Hpr Hres' Hbi Hdg Hnd]
  · iexists Hs', { B.a with W := W' }, B.J, i', B.cid, 0
    isplitr; · ipureintro; exact hdir
    isplitl [Hfk Hct']
    · iunfold walImgRow
      iunfold srvCrashRowsK
      iunfold srvSpineRow
      isplitl [Hfk]; · iexact Hfk
      isplitr; · iexact Hao'
      isplitl [Hct']; · iexact Hct'
      iexists jd
      isplitr; · ipureintro; exact ⟨hdR, hrR, hrne, hunder⟩
      iexact Hspd'
    isplitl [Hunl Hc1]
    · iunfold walFilesH
      iframe Hunl
      iapply (show osCallPerm (L := etcd_dist.atCtx L') (callKey B.a.R B.a.r) (1 : Qp).half ⊢
        osCallPerm (L := etcd_dist.atCtx L') (callKey B.a.R B.a.dir) (1 : Qp).half by rw [hdirk])
      iexact Hc1
    isplitl [Hc2 Hpr Hres']
    · iexists (1 : Qp)
      iapply walAreaHeld_intro (hG := ⟨G, etcd_dist.atCtx L'⟩) { B.a with W := W' } 1 hfacts.1 hfacts.2.1
      iframe Hao' Hpr Hres' Hc2
    isplitl [Hdg]
    · iapply (show walDanglingValid (hG := ⟨G, etcd_dist.atCtx L⟩) γ.cl (γ.snapLoc id) Hs' ⊢
        walDanglingValid (hG := ⟨G, etcd_dist.atCtx L'⟩) ({ γ with reg := r } : SrvRaft).cl
          (({ γ with reg := r } : SrvRaft).snapLoc id) Hs' from .rfl)
      rcases hHs' with rfl | rfl
      · iexact Hdg
      · iapply (walDanglingValid_restartHist (hG := ⟨G, etcd_dist.atCtx L⟩) γ.cl (γ.snapLoc id) B.Hs)
        iexact Hdg
    isplitl [Hbi]; · iexact Hbi
    iexact Hnd
  iexists γd', B.γm, c
  isplitr; · ipureintro; exact ⟨hsl, hc.1⟩
  isplitl [Hrow2]
  · iapply (show snapRowB2 (hG := ⟨G, etcd_dist.atCtx L'⟩) γ dd B.σ i2 γd' c ⊢
      snapRowB2 (hG := ⟨G, etcd_dist.atCtx L'⟩) ({ γ with reg := r } : SrvRaft) dd B.σ i2 γd' c from .rfl)
    iexact Hrow2
  isplitl [Hsnap']
  · iapply (show snapDirKeepR (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) γd'
        (srvImageM (hG := ⟨G, etcd_dist.atCtx L'⟩) γ) (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) ⊢
      snapDirKeepR (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) γd'
        (srvImageM (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r })
        (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) from .rfl)
    iexact Hsnap'
  isplitl [Hspre]
  · iexists _
    iapply (show snapDirPre (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) γd'
        (srvImageM (hG := ⟨G, etcd_dist.atCtx L'⟩) γ) (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) _ ⊢
      snapDirPre (hG := ⟨G, etcd_dist.atCtx L'⟩) (config.snapDirOf dd) γd'
        (srvImageM (hG := ⟨G, etcd_dist.atCtx L'⟩) { γ with reg := r })
        (fun j => monoNatLbOwn B.γm (uint.nat j + 1)) _ from .rfl)
    iexact Hspre
  iexact Hauth


end law

end crashK
end EtcdGrove
end Perennial
