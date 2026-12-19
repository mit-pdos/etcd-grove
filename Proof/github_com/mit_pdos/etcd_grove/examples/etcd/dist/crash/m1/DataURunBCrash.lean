/- Lean-first (no Rocq counterpart).

**A born member's running data store crosses a crash** (K3 row D10, the running store; I-B, I-L, I-S, I-F; option (A),
ledger 2026-12-11 "D10 (A)", "D10 Q2"): the born `.run` arm's rows -- the durable spine and the first start's probes as
`RestDB`'s, the backend **open** (its commit invariant at the payload `KB`, I-L's `dsKB` for the store: `bkKc_crash_current`), and
the snapshot directory **running** (its invariant, `snapDir_crashRawM`) with the record's images saved (`snapSaved` at
each `j ∈ d.snaps`, their certificates, the removal refuted) -- give, at `L'`, `RestDB` at the abstract state with `db`
the file the crash left (one of the payload's pair, `KB Dl Dn` returned) and the same `d.snaps` (each up to `eqD`:
`snapDirRawM_savedAll`). Generic in `KB` (the coordinator, 2026-12-11).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestDCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRawSaved
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRawRevive

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section keep
variable [GooseExts]

open Classical in
/-- (I-S; ledger 303b2db0e62) **The held images a crash keeps**: those of `s` at the indices `S` selects. -/
def snapsKeep (S : Nat → Prop) (s : GMap Nat backend.Data) : GMap Nat backend.Data :=
  GMap.filter (fun j _ => decide (S j)) s

open Classical in
theorem snapsKeep_lookup (S : Nat → Prop) (s : GMap Nat backend.Data) (j : Nat) :
    snapsKeep S s !! j = if S j then s !! j else none := by
  unfold snapsKeep
  rw [GMap.lookup_filter]
  by_cases h : S j <;> cases s !! j <;> simp [h, Option.filter]

theorem snapsKeep_some {S : Nat → Prop} {s : GMap Nat backend.Data} {j : Nat} {D : backend.Data}
    (h : snapsKeep S s !! j = some D) : S j ∧ s !! j = some D := by
  rw [snapsKeep_lookup] at h
  by_cases hS : S j
  · rw [if_pos hS] at h; exact ⟨hS, h⟩
  · rw [if_neg hS] at h; cases h

theorem snapsKeep_true (s : GMap Nat backend.Data) : snapsKeep (fun _ => True) s = s := by
  apply GMap.ext_iff'.2
  intro j
  show snapsKeep (fun _ => True) s !! j = s !! j
  rw [snapsKeep_lookup]; simp

end keep

/-! ## A born open's exchange-token name (#92 landing 2b-3 step 0) -/

open Classical in
/-- (#92 landing 2b-3 step 0; ledger "DataBorn's opens get their own exchange-token name") **A born open's
exchange-token name, derived from its crashed-side token name `γt`**: `c` when `γt = gnEnc c k`. The opener allocates the
pair with `token_alloc_q` (first `token gq`, then `token γt` at some `gnEnc gq k`), so the name is per open (each open
allocates its own `γt`) and the tuples that pin `γt` (`γK`, `γO`, `BornPh`) carry it with no field of their own. -/
def gqOf (γt : GName) : GName := if h : ∃ c k, γt = gnEnc c k then h.choose else 0

theorem gqOf_gnEnc (c k : Nat) : gqOf (gnEnc c k) = c := by
  unfold gqOf
  split
  · rename_i h
    obtain ⟨k', hk⟩ := h.choose_spec
    exact ((gnEnc_inj _ _ _ _ hk).2).symm
  · rename_i h
    exact absurd ⟨c, k, rfl⟩ h

theorem gnEnc_infinite (c : Nat) : PredInfinite (fun γ : GName => ∃ k, γ = gnEnc c k) := by
  intro xs
  refine ⟨gnEnc c (xs.foldr max 0 + 1), ⟨_, rfl⟩, fun hm => ?_⟩
  have h1 := foldr_max_ge xs _ hm
  have h2 := gnEnc_ge c (xs.foldr max 0 + 1)
  omega

section tokq
variable {GF : BundledGFunctors} [AllG GF]

/-- **A born open's two tokens**: its crashed-side token `γt` and its exchange token `gqOf γt`. -/
theorem token_alloc_q : ⊢ |==> ∃ γt, token (GF := GF) γt ∗ token (GF := GF) (gqOf γt) := by
  iintro
  imod token_alloc (GF := GF) with ⟨%gq, Hq⟩
  imod token_alloc_strong (GF := GF) (fun γ : GName => ∃ k, γ = gnEnc gq k) (gnEnc_infinite gq) with ⟨%γt, %hγ, Ht⟩
  obtain ⟨k, rfl⟩ := hγ
  imodintro
  iexists gnEnc gq k
  rw [gqOf_gnEnc]
  iframe Ht Hq


/-- (#92 landing 2b-3 step 0) **A born open's two tokens together**: its crashed-side token and its exchange token
(`gqOf γt`), as the born store's representation holds them (the `ropen` and `running` arms). -/
def tokQ (γt : GName) : IProp GF := iprop(token γt ∗ token (gqOf γt))

instance tokQ_timeless (γt : GName) : Timeless (tokQ (GF := GF) γt) := by
  unfold tokQ; infer_instance

theorem tokQ_alloc : ⊢ |==> ∃ γt, tokQ (GF := GF) γt := by
  iintro
  imod token_alloc_q (GF := GF) with ⟨%γt, Ht, Hq⟩
  imodintro
  iexists γt
  iunfold tokQ
  iframe Ht Hq

end tokq

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-S; ledger "the live install's lend", data-r5 lead 4) **What the store keeps of an image a live install took**, at
`ko = some (j, Dj)` (nothing at `none`): the other half of the claim on `<j>.snap.db` in the snapshot directory `js`
(code holds the first, `snapHeldQ … ½`: `storage.snapHeld_lend`), the directory's path at the roots `R`, the name's
durable crash promise, the settled durable file and the image's certificate. At a crash before the rename it is the
revival kit (`snapCrash.reviveG`, in `runB_crash`): the file goes back among the directory's files. -/
def lendRB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (R : Roots) :
    Option (w64 × backend.Data) → IProp GF
  | none => iprop(emp)
  | some (j, Dj) =>
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
    iprop(∃ (js i : Ino) (h : NamesH), ⌜h.cur !! snap.snapDBName j = some (.file i)⌝ ∗
      osPathS (L := Robust.atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
      osNames (L := Robust.atCtxD L) js (.only [snap.snapDBName j]) (DFrac.own (1 : Qp).half) h ∗
      nameCrash h js (snap.snapDBName j) (durNamed i) ∗ bbolt.fileHoldsMDurS i Dj ∗ □ img L j Dj)

/-- I-B. A running file is recovered through the commit invariant with
its current inode share, or through the opening record while the exchange
token is still available. The opening record needs a second credit to
follow its link to the commit invariant. -/
def runCrashB (L : GooseLocalGS GF) (i : Ino) (KB : backend.Data → backend.Data → IProp GF)
    (γt : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop((∃ (γb : BNames) (opened : Ino) (P : BParams) (W Pk Pkh : IProp GF)
      (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout : GName)
      (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
      (K : backend.Data → backend.Data → IProp GF),
      cmtInvKcH γb P W Pk Pkh Pr K IC Out gic gout γt Hk ∗
      backend.inoHold γb.db opened (gqOf γt) i ∗
      (∀ Dl Dn, K Dl Dn -∗ KB Dl Dn)) ∨
    ∃ (D : backend.Data) (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
      (gic gout : GName) (P : BParams) (W Pk : BNames → IProp GF),
      ∃ K : backend.Data → backend.Data → IProp GF,
        token (gqOf γt) ∗ £ 1 ∗ bkRecAt i D K IC Out gic gout γt (gqOf γt) P W Pk ∗
        (∀ Dl Dn, K Dl Dn -∗ KB Dl Dn))

/-- I-B. Resolve either handle before choosing which name survived. -/
theorem runCrashB_file (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (i0 J : Ino) (KB : backend.Data → backend.Data → IProp GF) (γt : GName)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      runCrashB L i0 KB γt -∗ token (GF := GF) γt ={⊤}=∗
      ∃ Dl Dn : backend.Data, KB Dl Dn ∗
        ∀ Dx : List Ino, ⌜V'.now.entry J go!"db" = some (.file i0)⌝ -∗ ⌜i0 ∉ Dx⌝ -∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
          ∃ D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗
            bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
            crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hlc #Hcr Hpin Htok
  iunfold runCrashB at Hpin
  icases Hpin with (⟨%γb, %opened, %P, %W, %Pk, %Pkh, %IC, %Out, %gic, %gout, %Hk, %Pr, %K, #Hinv, Hhold, Hstage⟩ |
    ⟨%D, %IC, %Out, %gic, %gout, %P, %W, %Pk, %K, Hq, Hlc2, #Hrec, Hstage⟩)
  · imod bkKc_crash_current Q L L' tt V' γb P W Pk Pkh opened i0 J K IC Out gic gout γt (gqOf γt) Hk Pr hQ nec
      $$ Hlc Hcr Hinv Hhold Htok with ⟨%Dl, %Dn, HK, Hfile⟩
    imodintro
    iexists Dl, Dn
    iframe Hfile
    iapply Hstage $$ HK
  imod backend.bkRecAt_crash i0 D K IC Out gic gout γt (gqOf γt) P W Pk $$ [Htok Hq Hlc Hlc2] with ⟨-, Hbody⟩
  · iframe Hrec Htok Hq Hcr Hlc Hlc2
  icases Hbody with (⟨%γd, %Dl', %Dn', Hdb, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · ihave HK := Hstage $$ HK
    imodintro
    iexists Dl', Dn'
    iframe HK
    iintro %Dx %hent %hi Hr
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γd i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hdb Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    ipureintro; exact hD'
  · ihave HK := Hstage $$ HK
    imodintro
    iexists Dl', Dn'
    iframe HK
    iintro %Dx %hent %hi Hr
    isimp only [dbFileDurCI, backend.onFs_some hfs'] at Hfd
    icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx tt V' i0 hi ⟨J, go!"db", hent⟩ Dn' $$ Hr Hfd
      with ⟨Hf', Hr⟩
    imodintro
    iexists Dn'
    iframe Hr
    isplitr; · ipureintro; exact .inr rfl
    iexact Hf'

/-- The running member may be between a defrag rename and directory
sync. A settled row has one file. During the rename, the old file and
the commit invariant's replacement supply the same committed image. -/
def runFilesB (L : GooseLocalGS GF) (old cur : Ino) (KB : Data → Data → IProp GF) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop((⌜old = cur⌝ ∗ ∃ γt : GName, runCrashB L cur KB γt ∗ token γt) ∨
    ∃ Dc : Data, dbFileDurCI old Dc ∗
      (£ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
        ∃ Dl : Data, KB Dl Dc ∗ dbFileDurCI cur Dc))

/-- The joint filesystem cut chooses the surviving inode. Keep the
choice outside the separate snapshot and directory recovery proofs. -/
theorem runFilesB_file (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (old cur i J : Ino) (KB : Data → Data → IProp GF)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll)
    (hn : i = old ∨ i = cur) (he : V'.now.entry J go!"db" = some (.file i))
    (Dx : List Ino) (hi : i ∉ Dx) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    £ 1 ∗ crashed (hC := (atCtxD L).goose_crashGS) ∗ runFilesB L old cur KB ∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ⊢
      |={⊤}=> ∃ Dl Dn D' : Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ KB Dl Dn ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i D' ∗
        crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i :: Dx) tt V' := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  unfold runFilesB
  iintro ⟨Hlc, #Hcr, Hfiles, Hr⟩
  icases Hfiles with (⟨%ha, %γt, Hci, Htk⟩ | ⟨%Dc, Hold, Hswap⟩)
  · have h : cur = i := (hn.elim (·.trans ha) id).symm
    isimp only [h] at Hci
    imod runCrashB_file Q L L' tt V' i J KB γt hQ nec
      $$ Hlc Hcr Hci Htk with ⟨%Dl, %Dn, HK, Hfile⟩
    imod Hfile $$ %Dx %he %hi Hr with ⟨%D', %hd, Hf, Hr⟩
    imodintro
    iexists Dl, Dn, D'
    iframe HK Hf Hr
    ipureintro; exact hd
  imod Hswap $$ Hlc Hcr with ⟨%Dl, HK, Hcur⟩
  ihave Hf : dbFileDurCI i Dc $$ [Hold Hcur]
  · rcases hn with rfl | rfl
    · iexact Hold
    · iexact Hcur
  have hfs := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  isimp only [dbFileDurCI, backend.onFs_some hfs] at Hf
  icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx tt V' i hi ⟨J, go!"db", he⟩ Dc
    $$ Hr Hf with ⟨Hf, Hr⟩
  imodintro
  iexists Dl, Dc, Dc
  iframe HK Hf Hr
  ipureintro; exact .inr rfl

/-- **A born store's running rows** (I-B, I-L, I-S, I-F; the `.run true` arm's durable part, see the module docstring):
no pending data or snapshot rename; the data root's rights, the durable spine and the first start's probes as `RestDB`'s;
`db` at the current file or its predecessor during defrag, with the recovery resources at payload `KB`
and the later credit (`dataBkOpen`'s, `backend.dbCrash`'s), and (ledger 2026-12-11,
"`RestDB`/`RestDR`/`dataRunB` take the provenance `r`") the payload's image certificates at `r` at the boot-window guard `o` (`dbCertP`; Data/K1 P2, 2026-12-12: the commit owner's stage share decides it, so the born store states it beside the crashed WAL, `kbStageB_atLaw`, where until then it was strict, `dbCertS`, ledger c8397ab880); the snapshot directory's invariant
at the removal facts `Rm` and its later credit (`snapDirKeep`), and (ledger "the live install's lend", data-r5 lead 4)
what the store keeps of an image a live install took (`lendRB … ko`); for each received image `j ∈ d.snaps`, its index saved
in the snapshot map with the image's certificate (I-S: `SaveDBFrom` returned before the store recorded it,
`snap/db.go:39-98`, `rafthttp/http.go:279,307`); the request-id prefix's invariant. (Ledger 303b2db0e62) Which held
images a removal fact is refuted for is the crash's argument (`runB_crash`'s filter), not a row. -/
def dataRunB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (r : Option Nat)
    (L : GooseLocalGS GF) (d : DA) (KB : backend.Data → backend.Data → IProp GF) (Rm : w64 → IProp GF)
    (ko : Option (w64 × backend.Data)) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜d.pend = .none ∧ d.ren = .none⌝ ∗
    (∃ (R : Roots) (jd jm js i0 : Ino) (hd hm hs : NamesH) (old : Ino) (nl : Nat),
      ⌜(c.dd, jd) ∈ R ∧ lvlOwnP jd hd go!"member" true ∧ CrashLeaves hs js go!"db" (durOldNew old i0) nl ∧
        hs.cur !! go!"db" = some (.file i0)⌝ ∗
      linkCopy L jd go!"member" (some go!"snap") (jm, hm) ∗
      osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗ osSpineDur jd [go!"member", go!"snap"] js ∗
      osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd ∗ touchLeft hd ∗
      osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
      Robust.dataSnapCall L (c.toN R) ∗
      osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗ commitLbOr L nl ∗
      £ 1 ∗ runFilesB L old i0 KB ∗
      □ (∀ (Dl Dn : backend.Data), KB Dl Dn -∗ KB Dl Dn ∗ dbCertP c.γ o r Dl ∗ dbCertP c.γ o r Dn) ∗
      £ 1 ∗ snapDirKeepR (config.snapDirOf c.dd) c.γsd (img L) Rm ∗ lendRB c img L R ko ∗
      dataRootU c L R) ∗
    □ (∀ (j : Nat) (D' : backend.Data), ⌜d.snaps !! j = some D'⌝ →
        ∃ (k : w64) (V : backend.Data), ⌜uint.nat k = j ∧ ∀ D0, eqD D0 V → eqD D0 D'⌝ ∗
          snapSaved c.γsd k ∗ □ img L k V) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- (ledger "the live install's lend", data-r5 lead 4) **The lend record is the revival kit**: its half claim on
`<j>.snap.db`, read against the crash (`nameCrash_crash`), names the lent file there (the name was durable). -/
theorem lendRB_revive (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (Dx : List Ino) (tt : Bool) (V' : Hist)
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (R : Roots) (ko : Option (w64 × backend.Data)) :
    ⊢ osSharedInv (L := atCtxD L) R -∗ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' -∗
      lendRB c img L R ko ={⊤}=∗
      crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ∗
        snapCrash.reviveG (hG := ⟨G, atCtxD L⟩) R (config.snapDirOf c.dd) V' (img L) ko := by
  rcases ko with _ | ⟨j, Dj⟩
  · simp only [lendRB, snapCrash.reviveG]
    iintro #Hsi Hr -
    imodintro
    isplitl [Hr]
    · iexact Hr
    · iempintro
  · iintro #Hsi Hr Hl
    simp only [lendRB]
    icases Hl with ⟨%js, %i, %h, %hh, #Hp, Hn, #Hnc, Hf, #Hi⟩
    imod nameCrash_crash Q (atCtxD L) (atCtxD L') Dx tt V' R js (snap.snapDBName j) (DFrac.own (1 : Qp).half) h
      (durNamed i) ⊤ (by simp) $$ Hsi Hr Hn Hnc with ⟨%hv, Hr, Hn⟩
    unfold durNamed at hv
    imodintro
    iframe Hr
    simp only [snapCrash.reviveG]
    iexists js, DFrac.discard, h, i
    iframe Hp Hn Hf Hi
    ipureintro; exact hv

/-- **The running born store crosses a crash** (see the module docstring): `RestDBRP` (at the guard `o`) at `L'` at the
state with `db` the file the crash left, one of the payload's pair (`KB Dl Dn` given back to the client), and (ledger
303b2db0e62) the held images the filter `S Dl` selects, each of which the payload refutes the removal of (`Hnr`: a
held image above the floor is on disk), at **any** removal row `Rm'` (`RestDB` beside any WAL `w` is the instance
`Rm' := rmLawW w _`). (Ledger "the live install's lend", data-r5 lead 4) A lent image `ko` (`lendRB`) is revived among
the directory's files (`snapDir_crashRawMK`), and the removal facts are weakened once into `Rm'` away from it (`HW`, a
wand that may own what refutes them: the born store's taken-index authority).
`Hdet`: images certified at one index agree up to `eqD` (the store's: K1's level, `Img_of_imageOn`). As
`restDB_crash`, the file system's configuration (`hfs`) and the length bound (`hdf`) are the deployment's; `hQ` is
`etcdCQ`'s first conjunct. -/
theorem runB_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (o : Prop) (r : Option Nat) (d : DA) (R : Roots) (KB : backend.Data → backend.Data → IProp GF)
    (Rm Rm' : w64 → IProp GF) (ko : Option (w64 × backend.Data)) (S : backend.Data → Nat → Prop) (F0 : IProp GF)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝) -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗
      (∀ S' : w64 → Prop, □ (∀ i, ⌜S' i⌝ → Rm i) -∗ □ (∀ i, ⌜S' i ∧ snapCrash.kidx ko ≠ some i⌝ → Rm' i)) -∗
      □ (∀ (k : w64) (Dl Dn : backend.Data), ⌜d.snaps !! uint.nat k ≠ none⌝ -∗ ⌜S Dl (uint.nat k)⌝ -∗ F0 -∗
        KB Dl Dn -∗ Rm' k -∗ False) -∗
      F0 -∗ dataRunB c img eqD o r L d KB Rm ko -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ Dl Dn D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ KB Dl Dn ∗ F0 ∗
        RestDBRP c img eqD o r Rm' L' { d with db := some D', snaps := snapsKeep (S Dl) d.snaps } := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro #Himg #Hdet #Hcr HW #Hnr HF0 HR Hin Hic
  iunfold dataRunB at HR
  icases HR with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %cur, %hd, %hm, %hs, %old, %nl,
    ⟨%hrd, %hown, %sss, %hi⟩, Hcpy, #Hsdm, #Hsm, #Hsp, Hcd, -, Hcm, -, Hdbn, #Hnl, Hlc1, Hfiles, #HKc, Hlc2, Hkeep,
    Hlend, Hroot⟩, #Hsv, #Hid⟩
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%Dc, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd
  have hfit := snap.pathFits_snapDBPath hdf
  -- the spine at the crashed tree (`dataSpineRestU_crash`'s first steps)
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"member", go!"snap"] jd js
    $$ Hsi Hr Hsp with ⟨%hwk, Hr⟩
  obtain ⟨jm', h1, h2⟩ := memberCrash.walk_two hwk
  imod memberCrash.osSpineDur_crash Q (atCtxD L) (atCtxD L') Dc true V' R0 ⊤ (by simp) [go!"snap"] jm js
    $$ Hsi Hr Hsm with ⟨%hwm, Hr⟩
  have ejm : jm' = jm := (hw.2.2.2.2 _ _ _ _ _ h2 (walk_one hwm)).1
  have h1m : V'.now.entry jd go!"member" = some (.dir jm) := ejm ▸ h1
  have hk : callKey R0 (config.snapDirOf c.dd) = callKey R0 c.dd := by
    rw [hsd]; exact callKey_joinPath hRok hrd _
  ihave Hown : Robust.dataSnapOwnJ L' (c.toN R0) $$ [Hcp]
  · iunfold Robust.dataSnapOwnJ; iframe Hos; simp only [DataNU.toN_R, DataNU.toN_dd]; rw [hk]; iexact Hcp
  -- Read the two probes together with the discarded member link.
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb0
  ihave #Hlb : osCommitLb (L := atCtxD L) nl $$ []
  · iunfold commitLbOr at Hnl
    icases Hnl with (%h0 | #H)
    · subst h0; iexact Hlb0
    · iexact H
  obtain ⟨ssd, hn0⟩ := hown
  isimp only [linkCopy] at Hcpy
  icases Hcpy with ⟨%hlk, %hlf, #Hlk⟩
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own (1 : Qp).half), ((js, NameSet.only [go!"db"], hs), DFrac.own (1 : Qp).half),
      ((jd, NameSet.only [go!"member"], hlk), DFrac.discard)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_cons.2
    isplitr; · iexact Hlk
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ nl ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, hK2, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have hdb : durOldNew old cur (V'.now.entry js go!"db") := by
    rw [hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])]
    apply sss K
    rintro ⟨y, e, E⟩ hm hy
    exact hK2 (js, NameSet.only [go!"db"], hs) (by simp) y e E hm hy
  obtain ⟨i, hdbV, hn⟩ : ∃ i, V'.now.entry js go!"db" = some (.file i) ∧ (i = old ∨ i = cur) := by
    rcases hdb with h | h
    · exact ⟨old, h, .inl rfl⟩
    · exact ⟨cur, h, .inr rfl⟩
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  -- The discarded member link and both probes were read at the same cut.
  have hfm : lvlFactK jm hm go!"snap" K := hlf _ _ rfl rfl K trivial (by
    rw [← hK3 (jd, NameSet.only [go!"member"], hlk) (by simp) _ (by simp [NameSet.Mem])]; exact h1m)
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact hfm.2.1
  have hnms : (∀ b, (V'.now.entry jd b).isSome → b ∈ [go!".touch", go!"member"]) ∧
      (∀ b, (V'.now.entry jm b).isSome → b ∈ [go!".touch", go!"snap"]) :=
    ⟨namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb))) (hn0 K),
     namesIn_of_off _ _ (by simp)
      (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb))) hfm.2.2⟩
  -- the rows at `L'`, the `db` file and the snapshot directory being this arm's
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      iprop(£ 1 ∗ runFilesB L old cur KB)
      iprop(∃ Dl Dn D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗ KB Dl Dn ∗
        bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i D')
      iprop(∃ (M' : GMap w64 backend.Data) (E : GMap w64 Unit),
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L') Rm' M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp [Hlc1 Hfiles] [] [Hlc2 Hkeep Hlend HW]
    with ⟨%D', HP, Hf', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iframe Hlc1 Hfiles
  · iintro %Dx %hDx Hr ⟨Hlc, Hfiles⟩
    have hiD : i ∉ Dx := fun hm => hDx i hm _ hdbV
    imod runFilesB_file Q L L' true V' old cur i js KB hQ nec hn hdbV Dx hiD
      $$ [$Hlc $Hcr $Hfiles $Hr] with ⟨%Dl, %Dn, %D2, %hD2, HK, Hf, Hr⟩
    imodintro
    iexists [i]
    simp only [List.singleton_append]
    iframe Hr
    isplitr [HK Hf]
    · ipureintro
      intro x hx
      rcases List.mem_cons.1 hx with rfl | h
      · exact ⟨fun k => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db k).symm),
          file_ne_of_ne hw hdbV (.inr (by decide))⟩
      · exact ⟨fun k => hDx x h _, hDx x h _⟩
    iexists Dl, Dn, D2
    iframe HK Hf
    ipureintro; exact hD2
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    -- (ledger "the live install's lend") the lend record, its name read across the crash: the revival kit
    imod lendRB_revive Q L L' Dx true V' c img R0 ko $$ Hsi Hr Hlend with ⟨Hr, Hkit⟩
    ihave Hkeep := snapCrash.keepInput_keepR (atCtxD L) _ _ _ _ $$ Hkeep
    imod snapCrash.snapDir_crashRawMK (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R0 js
        (config.snapDirOf c.dd) c.γsd (img L) (img L') Rm Rm' ko hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hlc2 Hkeep Hcr HW Himg Hk Hsi Hr Hdo Hslots Hkit with ⟨%D4, %M, %M', %E, -, Hraw', Hr⟩
    imodintro
    iexists D4
    iframe Hr
    iexists M', E
    iexact Hraw'
  icases HP with ⟨%M', %E, Hraw'⟩
  icases Hf' with ⟨%Dl, %Dn, %D0, %hD0, HK, Hf'⟩
  icases HKc $$ HK with ⟨HK, #Hl, #Hn⟩
  ihave #Hdc : dbCertP (hG := ⟨G, atCtxD L'⟩) c.γ o r D0 $$ []
  · rcases hD0 with rfl | rfl
    · iapply (dbCertP_gen G L L' c.γ o r _) $$ Hl
    · iapply (dbCertP_gen G L L' c.γ o r _) $$ Hn
  icases snapCrash.snapDirRawM_savedAll_dom (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L') Rm' M' E
      iprop(KB Dl Dn ∗ F0) (fun j => snapsKeep (S Dl) d.snaps !! j) eqD $$ [] Hdet [] [HK HF0] Hraw'
      with ⟨Hraw', ⟨HK, HF0⟩, %hsn⟩
  · iintro !> %j %D' %hj
    have hj' := (snapsKeep_some hj).2
    icases Hsv $$ %j %D' %hj' with ⟨%k, %V, %hk, #Hs, #Hi⟩
    iexists k, V
    isplitr; · ipureintro; exact hk
    isplitr
    · iapply (show snapSaved (hG := ⟨G, atCtxD L⟩) c.γsd k ⊢ snapSaved (hG := ⟨G, atCtxD L'⟩) c.γsd k from by
        unfold snapSaved; exact .rfl) $$ Hs
    iintro !>; iapply Himg $$ Hi
  · iintro !> %k %hk ⟨HK, HF0⟩ Hrm
    have hk' : snapsKeep (S Dl) d.snaps !! uint.nat k ≠ none := hk
    rw [snapsKeep_lookup] at hk'
    by_cases hS : S Dl (uint.nat k)
    · rw [if_pos hS] at hk'
      iapply Hnr $$ %k %Dl %Dn %hk' %hS HF0 HK Hrm
    · rw [if_neg hS] at hk'; exact absurd rfl hk'
  · iframe HK HF0
  icases snapCrash.snapDirRawM_savedE (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
    Rm' M' E $$ Hraw' with ⟨Hraw', #HsE⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  imodintro
  iexists Dl, Dn, D0
  iframe HK HF0
  isplitr; · ipureintro; exact hD0
  iunfold RestDBRP
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, i, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), D0, M', E
  isplitr
  · ipureintro
    refine ⟨hrd, probeSettled_namesOf V' hV2 jd _ ht1, probeSettled_namesOf V' hV2 jm _ ht2, namesOf_nil_settled V' hV2 js _,
      dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, rfl, ?_, hsn⟩
    · rw [memberCrash.namesOf_only_cur]; exact hdbV
  iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hdc Hraw' Hroot


end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
