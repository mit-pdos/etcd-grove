/- Lean-first (no Rocq counterpart).

# The open backend keep's crash at a first start, with `init`'s leftover (hF0e S3c, 2026-12-06)

What the open backend keep at the payload `srvKBF` (`KeepB`'s body, `BackendKeep.lean`; hF0e D1, 2026-12-07: `KeepB`
is at `srvKBF` since) gives at a crash beside the WAL row's `wal.Create` tie (`srvCreateTie`):
the `db` file `k.i0`, taken out of the crash rest, left as `dbLeft i0 blank` or as `bbolt.fileInitC i0`, the bytes
a crash inside `Open`'s `init` leaves (bbolt's `fileHoldsMDurCI`'s second arm).

`memberBackendF0.law` (`MemberFirstF0e.lean`) asks for `dbLeft` alone, which this could not give before `dbLeft`
gained the `fileInitC` arm (hF0e S3d, 2026-12-06; `memberBackendF0_law_bodyF` now gives the law at `KeepB`'s body
over `srvKBF`). S3c's finding (`/shared/tmp/zeldovich-proving-3/hf0e/helper-s3c-progress.md`):
* bbolt's crash record exists while its crash invariant is at phase `init` (the crash-mode `Open` commits its
  caller's update at the create, `open_alloc_initG`), and `init`'s end changes nothing the record sees (`syncPrem`'s
  `bR a ⊣⊢ bR a'`), so the crash's `init` arm cannot be refuted from the record, at either `blank`;
* `fileInitC`'s images are not all `dbLeft`'s: meta 0 valid over its pages beside a torn meta 1 is neither
  `initLeft` (some meta valid over pages) nor an image (`fileOK` needs `1 ≤ txid`); init's database (meta 1 valid)
  is an image whose receipt `⧖ 1` nothing here carries.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberFirstF0e
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendKeep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace memberCrash

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section f0i
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (hF0e S3c) **A settled file under the payload, beside the tie, is `dbLeftK`'s** (hNS H7, N4 (d)): at `blank = true` any data; at
`blank = false` the tie's own `γc` (`own 1`, `none`) refutes `srvKBF`'s `γc`-shot branches, leaving `bkPreImage`, the
empty data or the meta bucket alone. -/
theorem srvKBF_tie_dbLeft (L L' : GooseLocalGS GF) (k : SrvKN GF) (blank : Bool) (D : Data) (i : Ino) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; srvKBF k D D) -∗ srvCreateTie k blank -∗
      bbolt.fileHoldsMDurC (hG := ⟨G, etcd_dist.atCtx L'⟩) i D -∗ dbLeftK (hG := ⟨G, etcd_dist.atCtx L'⟩) i blank := by
  iintro HK Ht Hf
  unfold dbLeftK
  iright
  iexists D
  cases blank
  rotate_left
  · iright; isplitr; · ipureintro; rfl
    iapply bbolt.fileHoldsMDurC_dur (hG := ⟨G, etcd_dist.atCtx L'⟩) i D $$ Hf
  ileft; iframe Hf
  · unfold srvCreateTie
    icases Ht with (⟨-, Hc⟩ | ⟨%h, -⟩)
    rotate_left
    · exact absurd h (by decide)
    unfold srvKBF
    icases HK with (⟨⟨%key, #Hk⟩, -⟩ | ⟨-, (%hp | ⟨⟨%key, #Hk⟩, -⟩)⟩)
    · ihave %he := dghostVar_agree k.γc _ _ _ _ $$ Hc Hk
      cases he
    · ipureintro; exact hp.1
    · ihave %he := dghostVar_agree k.γc _ _ _ _ $$ Hc Hk
      cases he

/-- (hNS H7, N4 T4 rev. 2, 2026-12-08; etcd-grove-03 #84 7515997593, §2's last part) **The law (O4) at the payload
`srvKBF kp`** (`bootstrapContractK`'s `srvOpenLeftLaw`, dist's discharge): at any new generation, a crash's file under
the payload at one of its data, with `γc` pending, is `dbLeftK … false`: `srvKBF_at`, then `init`'s leftover
(`fileInitC`) to `dbLeftK`'s first arm and the settled file (`fileHoldsMDurC`) to its second (N4 (c2)), where the pending `γc`
refutes `srvKBF`'s `γc`-shot branches (`srvKBF_tie_dbLeft`'s argument at `blank = false`). -/
theorem srvKBF_openLeftLaw (L : GooseLocalGS GF) (kp : SrvKN GF) :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; srvOpenLeftLaw (srvKBF kp) kp.γc) := by
  unfold srvOpenLeftLaw
  iintro !> %L' %i %Dl %Dn %D' %hD' HK Hc Hf
  ihave HK := (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; srvKBF_at kp Dl Dn D' hD') $$ HK
  unfold bbolt.fileHoldsMDurCI
  icases Hf with (Hf | ⟨-, Hi⟩)
  · unfold dbLeftK
    iright
    iexists D'
    ileft
    iframe Hf
    unfold srvKBF
    icases HK with (⟨⟨%key, #Hk⟩, -⟩ | ⟨-, (%hp | ⟨⟨%key, #Hk⟩, -⟩)⟩)
    · ihave %he := dghostVar_agree kp.γc _ _ _ _ $$ Hc Hk
      cases he
    · ipureintro; exact hp.1
    · ihave %he := dghostVar_agree kp.γc _ _ _ _ $$ Hc Hk
      cases he
  · unfold dbLeftK; ileft; iexact Hi

/-- (hF0e S3c, 2026-12-06) **The open backend keep at `srvKBF`, crashed beside the tie**: `KeepB`'s body at the
payload `srvKBF` (the commit invariant opened with `crashed` and closed on its crashed side, as in
`memberBackendF_law_KeepB`), the row's tie, `crashed` and the crash rest before any file was taken give the inode
`k.i0` the crashed tree names `db` in `k.J`, taken, and its file as a first start leaves it (`dbLeft`, by
`srvKBF_tie_dbLeft`) or as a crash inside `Open`'s `init` leaves it (`bbolt.fileInitC`, bbolt's crash record's
`init` arm, which no fact here refutes). -/
theorem keepBF_crash_left (L L' : GooseLocalGS GF) (V' : Hist) (k : SrvKN GF) (Q : OsState → OsState → Prop)
    (blank : Bool) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') :
    ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
        iprop(∃ (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → Data → IProp GF) (gic gout γt gq : GName),
          ⌜γ.db = k.γb⌝ ∗ cmtInvKc γ P W Pk (srvKBF k) IC (srvOutK k) gic gout γt ∗ inoHold γ.db k.i0 gq k.i0 ∗
            token γt ∗ £ 1 ∗ srvDbName k)) -∗
      srvCreateTie k blank -∗ crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' ={⊤}=∗
      ∃ i0 : Ino, ⌜V'.now.entry k.J go!"db" = some (.file i0)⌝ ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [i0] false V' ∗
        (bbolt.fileInitC (hG := ⟨G, etcd_dist.atCtx L'⟩) i0 ∨ dbLeftK (hG := ⟨G, etcd_dist.atCtx L'⟩) i0 blank) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iintro Hk Ht #Hcr Hrest
  icases Hk with ⟨%γ, %P, %W, %Pk, %IC, %gic, %gout, %γt, %gq, %hγ, #Hinv, Htag, Htok, Hlc, Hdn⟩
  iunfold srvDbName at Hdn
  icases Hdn with ⟨%hfs, #Hsh, %h, Hn, #Hnc⟩
  -- first phase: the crashed tree's entry
  imod nameCrash_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.h.R k.J go!"db" (DFrac.own (1 : Qp).half) h
      (durNamed k.i0) ⊤ (by simp) $$ Hsh Hrest Hn Hnc with ⟨%hdb, Hrest, -⟩
  unfold durNamed at hdb
  -- the body out of the commit invariant, closed on its crashed side
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : Data, dbCrashKeepA γ.db k.i0 Dl Dn ∗ srvKBF k Dl Dn) ∨
      (∃ Dl Dn : Data, dbFileDurCI k.i0 Dn ∗ srvKBF k Dl Dn))) $$ [Htok Htag Hlc]
  · iunfold cmtInvKc at Hinv
    icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
    iinv Hinv with Hb Hclose
    imod lc_fupd_elim_later $$ Hlc Hb with Hb
    icases Hb with (Hb | ⟨-, Ht⟩)
    rotate_left
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
    iunfold cmtBodyLast at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -, -⟩ | Hsw | ⟨-, -, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod backend.inoHold_agree γ.db k.i0 gq k.i0 _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · -- (#92 landing 2b-3 stage 2) a crash during the swap: the record or the old file durable
      ihave Hsw := backend.cmtSwapL_forget _ _ _ _ _ _ $$ Hsw
      icases backend.cmtSwapK_crash _ _ _ _ _ $$ Hsw with ⟨%Dl, %Dc, %i, Hi, Hrec, HK⟩
      imod backend.inoHold_agree γ.db k.i0 gq k.i0 _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      icases Hrec with (Hrec | Hfd)
      · ileft; iexists Dl, Dc; iframe HK; iapply backend.dbCrashKeepA_of _ _ _ _ $$ Hrec
      · iright; iexists Dl, Dc; iframe Hfd HK
    · imod backend.inoHold_agree γ.db k.i0 gq k.i0 _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · imod backend.inoHold_agree γ.db k.i0 gq k.i0 _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      iright
      iexists Dl, Dn
      iframe HK
      iapply backend.dbFileDurC_CI _ _ $$ Hfd
    · iexfalso
      iapply token_exclusive γt $$ Htok Ht
  imod Hbody with Hbody
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hfc⟩ := hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  icases Hbody with (⟨%Dl, %Dn, Hrec, HK⟩ | ⟨%Dl, %Dn, Hfd, HK⟩)
  · rw [hγ]
    icases backend.dbCrashKeepA_R _ _ _ _ $$ Hrec with ⟨%γr, Hrec, -⟩
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') γr k.i0
        Dl Dn hQ [] (by simp) V' ⟨k.J, hdb⟩ ⊤ $$ Hrec Hcr Hrest with ⟨%D', %hD', Hf', Hrest⟩
    ihave HK := srvKBF_at k Dl Dn D' hD' $$ HK
    imodintro
    iexists k.i0
    isplitr; · ipureintro; exact hdb
    iframe Hrest
    unfold bbolt.fileHoldsMDurCI
    icases Hf' with (Hf' | ⟨-, Hi⟩)
    · iright
      iapply srvKBF_tie_dbLeft L L' k blank D' k.i0 $$ HK Ht Hf'
    · ileft; iexact Hi
  · -- (#92 landing 2b-3 stage 3a) the file in its crash-left form (the swap's reopen)
    isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurCI_crash Q (etcd_dist.atCtx L) (etcd_dist.atCtx L') [] false V' k.i0 (by simp)
        ⟨k.J, go!"db", hdb⟩ Dn $$ Hrest Hfd with ⟨Hf', Hrest⟩
    ihave HK := srvKBF_at k Dl Dn Dn (Or.inr rfl) $$ HK
    imodintro
    iexists k.i0
    isplitr; · ipureintro; exact hdb
    iframe Hrest
    unfold bbolt.fileHoldsMDurCI
    icases Hf' with (Hf' | ⟨-, Hi⟩)
    · iright
      iapply srvKBF_tie_dbLeft L L' k blank Dn k.i0 $$ HK Ht Hf'
    · ileft; iexact Hi

/-- (hF0e S3d, 2026-12-06) **`memberBackendF0.law` at `KeepB`'s body over `srvKBF`** (`KeepB` with `srvKBF` in
place of `srvKB`, the hF0e plan's D1, wired 2026-12-07: `memberBackendF0_law_KeepB`): `keepBF_crash_left`, whose `fileInitC` leftover is `dbLeft`'s
second arm. -/
theorem memberBackendF0_law_bodyF :
    memberBackendF0.law (G := G) (fun L k =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
      iprop(∃ (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → Data → IProp GF) (gic gout γt gq : GName),
        ⌜γ.db = k.γb⌝ ∗ cmtInvKc γ P W Pk (srvKBF k) IC (srvOutK k) gic gout γt ∗ inoHold γ.db k.i0 gq k.i0 ∗
          token γt ∗ £ 1 ∗ srvDbName k)) := by
  intro L L' V' k Q blank hQ
  iintro Hk Ht Hcr Hr
  imod keepBF_crash_left L L' V' k Q blank hQ $$ Hk Ht Hcr Hr with ⟨%i0, %hi, Hr, Hd⟩
  imodintro
  iexists i0
  iframe Hr
  isplitr; · ipureintro; exact hi
  icases Hd with (Hi | Hd)
  · unfold dbLeftK; ileft; iexact Hi
  · iexact Hd

end f0i

section keepB
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics fsExt] [FsSemOk] [Hf : HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (hF0e D1, 2026-12-07) **`memberBackendF0.law` at the open backend keep** `bkImage.KeepB`, now over `srvKBF`: its
body is `memberBackendF0_law_bodyF`'s. -/
theorem memberBackendF0_law_KeepB : memberBackendF0.law (bkImage.KeepB (G := G)) :=
  memberBackendF0_law_bodyF

variable [go.BasicIntoValInj] in
/-- (hF0e D1, 2026-12-07) **B4-F0 with the backend open, at the concrete backend keeps**: `memberFirstCrashF0e.law`
at `bkImage.KeepB`/`bkImage.KeepBc` (theorem A's `hF0e`, `EtcdBootCOff.lean`), by `memberFirstCrashF0e_law_holds`
from `memberBackendF0_law_KeepB`, over the WAL's W1 (`hQ`), bbolt's crash premise (`hA1`), the configuration's WAL
directory (`hwd`) and the receipt bound (`hrb`): at theorem A's arguments, `fun _ _ h => h.2`, `fun _ _ h => h.1`,
`rfl` and its `hrb62`. -/
theorem memberFirstCrashF0e_law_KeepB (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir')
    (hrb : ReceiptBoundLe GF (2 ^ 62)) :
    memberFirstCrashF0e.law C cfg id (bkImage.KeepB (G := G)) (bkImage.KeepBc (G := G)) Q :=
  memberFirstCrashF0e_law_holds C cfg id _ _ Q hQ hA1 hwd hrb memberBackendF0_law_KeepB

end keepB

end memberCrash
end EtcdGrove
end Perennial
