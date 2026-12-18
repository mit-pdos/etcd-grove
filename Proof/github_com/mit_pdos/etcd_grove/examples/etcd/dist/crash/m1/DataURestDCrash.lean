/- Lean-first (no Rocq counterpart).
**A born member's data directory at rest crosses a crash** (K3 rows D8/D10, the closed case; I-B, I-S, I-F; option (A),
ledger 2026-12-11 "D10 (A)"): `RestDB` of generation `L`, the crash glue's data share (`dataInU`) and the request-id
issuer's crash rest give `RestDB` of `L'` at the **same** abstract state: the settled `db` file crosses settled
(`fileHoldsMDurCI_crash`), the durable spine and the first start's probes cross as m1's idle rest's do
(`dataIdleU_crash3G`), and the snapshot directory keeps its durably named files (`snapDirRawM_crash`: the names `E` kept,
every file of `E` kept by `keepM`), so `d.snaps` is the same; the removal row crosses by the caller's map
(`restDBR_crash`), the removal law beside the WAL's crash (`restDB_crash`: `rmLawW_crash`). This is the born arm of
`restTransferD` (`restTransferD_split`'s `hB`) and the closed-backend case of the store's crash law.
Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestW
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur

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

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The durably named files survive `keepM`: a name of `E` is kept (`keepP`'s second arm). -/
theorem keepM_of_E {V' : Hist} {J : Ino} {E : GMap w64 Unit} {M : GMap w64 backend.Data} {k : w64}
    (hE : E !! k ≠ none) : snapCrash.keepM V' J E M k = M !! k := by
  unfold snapCrash.keepM
  cases h : M !! k with
  | none => rfl
  | some D => simp [snapCrash.keepP, hE]

/-- **A born member's data directory at rest crosses a crash** (see the module docstring), its removal row along the
caller's map (`HRm`). As `restDU_crash`: the file system's configuration (`hfs`) and the data directory's length bound
(`hdf`) are the deployment's. -/
theorem restDBR_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (r : Option Nat) (Rm Rm' : w64 → IProp GF) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ □ (∀ k, Rm k -∗ Rm' k) -∗ RestDBR c img eqD r Rm L d -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDBR c img eqD r Rm' L' d := by
  obtain ⟨⟨Sc, okc, hasc, nec⟩, hcx⟩ := id hfs
  have hSc : Sf = Sc := Hf.sem_eq.symm.trans hasc.sem_eq
  subst hSc
  obtain rfl : okc = Of := Subsingleton.elim _ _
  obtain rfl : hasc = Hf := Subsingleton.elim _ _
  iintro #Himg #HRm HR Hin Hic
  iunfold RestDBR at HR
  icases HR with ⟨%hpr, ⟨%R0, %jd, %jm, %js, %i, %hd, %hm, %hs, %D, %M, %E,
    ⟨%hrd, %ssd, %ssm, %sss, %hln, %hdb, %hi, %hsn⟩, #Hsdm, #Hsm, #Hsp, Hcd, Htd, Hcm, Htm, -, Hdbn, Hf, #Hdc, Hraw,
    Hroot⟩, #Hid⟩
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
  -- the probes, as the settled claims keep them
  ihave Htp : iprop(⌜touchP (fun b => hd.cur !! b) ∧ touchP (fun b => hm.cur !! b)⌝) $$ [Htd Htm]
  · iunfold touchLeft at Htd Htm
    icases Htd with (%ht | ⟨%i, %ht, -⟩) <;> icases Htm with (%ht' | ⟨%i', %ht', -⟩) <;> ipureintro <;>
      simp only [touchP] <;> simp_all
  icases Htp with %htp
  imod (osCommitLb_zero (L := atCtxD L)) with #Hlb
  ihave Hcl : osClaims (atCtxD L) [((jd, NameSet.except [go!"member"], hd), DFrac.own 1),
      ((jm, NameSet.except [go!"snap"], hm), DFrac.own 1), ((js, NameSet.only [go!"db"], hs), DFrac.own 1)]
      $$ [Hcd Hcm Hdbn]
  · iunfold osClaims
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcd]; · iexact Hcd
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hcm]; · iexact Hcm
    iapply BigSepL.bigSepL_cons.2
    isplitl [Hdbn]; · iexact Hdbn
    iapply BigSepL.bigSepL_nil.2; iempintro
  imod crashRest_region' Q (atCtxD L) (atCtxD L') Dc true V' R0 _ 0 ⊤ (by simp) $$ Hsi Hr Hcl Hlb
    with ⟨%hRC, Hr, -⟩
  obtain ⟨K, -, -, hK3⟩ := hRC
  have eD : V'.now.entry jd go!".touch" = hd.valAfter jd K go!".touch" :=
    hK3 (jd, NameSet.except [go!"member"], hd) (by simp) _ touch_mem_exceptMember
  have eM : V'.now.entry jm go!".touch" = hm.valAfter jm K go!".touch" :=
    hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) _ touch_mem_exceptSnap
  have eDb : V'.now.entry js go!"db" = hs.cur !! go!"db" :=
    (hK3 (js, NameSet.only [go!"db"], hs) (by simp) go!"db" (by simp [NameSet.Mem])).trans (sss K go!"db")
  have htd : touchP (V'.now.entry jd) := by
    simp only [touchP]; rw [eD]; exact (ssd K).2
  have htm : touchP (V'.now.entry jm) := by
    simp only [touchP]; rw [eM]; exact (ssm K).2
  have hnms := dataLeftNamesU_entry (T := V'.now) K hln
    (fun b hb => (hK3 (jd, NameSet.except [go!"member"], hd) (by simp) b (mem_exceptOne hb)))
    (fun b hb => (hK3 (jm, NameSet.except [go!"snap"], hm) (by simp) b (mem_exceptOne hb)))
  have hdbV : V'.now.entry js go!"db" = some (.file i) := by rw [eDb]; exact hi
  -- the rows at `L'`, the `db` file and the snapshot directory being this arm's
  have h3 := dataIdleU_crash3G Q L L' Dc true V' Js (c.toN R0) jd jm js
      (bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L⟩) i D)
      (bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i D)
      iprop(∃ M' : GMap w64 backend.Data, ⌜∀ k, M' !! k = snapCrash.keepM V' js E M k⌝ ∗
        snapCrash.snapDirRawM (hG := ⟨G, atCtxD L'⟩) R0 (config.snapDirOf c.dd) c.γsd (img L')
          Rm' M' E)
      hrd hfs hV2 hw h1m htd htm (hJs jd hrd) hsd hfit (hD jd hrd)
  simp only [DataNU.toN_R, DataNU.toN_dd] at h3
  imod h3 $$ Hr Hsi Hsi' HJs Hown Hsp Hf [] [Hraw]
    with ⟨%D', HP, Hf', #Hsp', #Hsm', #Hsdm', Hjd', Ht1, Hjm', Ht2, Hcall', HdbN, Hr⟩
  · iintro %Dx %hDx Hr Hf
    have hiD : i ∉ Dx := fun hm => hDx i hm _ hdbV
    icases bbolt.fileHoldsMDurCI_crash Q (atCtxD L) (atCtxD L') Dx true V' i hiD ⟨js, go!"db", hdbV⟩ D $$ Hr Hf
      with ⟨Hf, Hr⟩
    imodintro
    iexists [i]
    simp only [List.singleton_append]
    iframe Hf Hr
    ipureintro
    intro x hx
    rcases List.mem_cons.1 hx with rfl | h
    · exact ⟨fun k => file_ne_of_ne hw hdbV (.inr (Robust.snapDBName_ne_db k).symm),
        file_ne_of_ne hw hdbV (.inr (by decide))⟩
    · exact ⟨fun k => hDx x h _, hDx x h _⟩
  · iintro %Dx %hJ %hDx Hr #Hk Hdo Hslots
    imod snapCrash.snapDirRawM_crash (nec := nec) Q (atCtxD L) (atCtxD L') Dx true V' hV2 R0 js
        (config.snapDirOf c.dd) c.γsd (img L) (img L') Rm Rm' M E hJ
        (fun x hx => (hDx x hx).1) (fun x hx => (hDx x hx).2)
        $$ Hraw Hsi HRm Himg Hk Hr Hdo Hslots with ⟨%D4, %M', %hM', Hraw', Hr⟩
    imodintro
    iexists D4
    iframe Hr
    iexists M'
    iframe Hraw'
    ipureintro; exact hM'
  icases HP with ⟨%M', %hM', Hraw'⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  ihave Hroot := dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath [Hsp']
  · iright; iexists jd, js; iframe Hsp'; ipureintro; exact hrd
  icases touchLeft_kindK L' _ $$ Ht1 with ⟨%ht1, Ht1⟩
  icases touchLeft_kindK L' _ $$ Ht2 with ⟨%ht2, Ht2⟩
  imodintro
  ihave #Hdc' := (dbCertS_gen G L L' c.γ r D) $$ Hdc
  iunfold RestDBR
  isplitr; · ipureintro; exact hpr
  iframe Hid'
  iexists R0, jd, jm, js, i, namesOf V' jd (.except [go!"member"]), namesOf V' jm (.except [go!"snap"]),
    namesOf V' js (.only [go!"db"]), D, M', E
  isplitr
  · ipureintro
    refine ⟨hrd, probeSettled_namesOf V' hV2 jd _ ht1, probeSettled_namesOf V' hV2 jm _ ht2, namesOf_nil_settled V' hV2 js _,
      dataLeftNamesU_namesOf V' hV2 jd jm hnms.1 hnms.2, hdb, ?_, ?_⟩
    · rw [memberCrash.namesOf_only_cur]; exact hdbV
    · intro j D'
      intro hj
      obtain ⟨k, D'', hk, hE, hMk, heq⟩ := hsn j D' hj
      exact ⟨k, D'', hk, hE, by rw [hM' k, keepM_of_E hE]; exact hMk, heq⟩
  iframe Hsdm' Hsm' Hsp' Hjd' Ht1 Hjm' Ht2 Hcall' HdbN Hf' Hdc' Hraw' Hroot

/-- **A born member's data directory at rest beside the WAL crosses a crash with the WAL** (`restDBR_crash` at the
removal law, `rmLawW_crash`): `RestDB` beside `w` at `L`, the WAL's crash `w` to `w'`, give `RestDB` beside `w'` at
`L'`. -/
theorem restDB_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (r : Option Nat) (w w' : Robust.WalAbs) (hc : Robust.walAbsCrash w w') (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDB c img eqD r w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDB c img eqD r w' L' d := by
  iintro #Himg HR Hin Hic
  iunfold RestDB at HR
  iunfold RestDB
  iapply restDBR_crash Q L L' V' c img eqD r (rmLawW w d) (rmLawW w' d) d R hfs hdf $$ Himg [] HR Hin Hic
  iintro !> %k Hk
  iapply rmLawW_crash hc d k $$ Hk

/-- **The born arm of `restTransferD`** (`restTransferD_split`'s `hB`): `restDB_crash` into theorem A's `RestD`. -/
theorem restDB_crashR (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (r : Option Nat) (w w' : Robust.WalAbs) (hc : Robust.walAbsCrash w w') (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ RestDB c img eqD r w L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDR c img eqD r w' L' d := by
  iintro #Himg HR Hin Hic
  imod restDB_crash Q L L' V' c img eqD r w w' hc d R hfs hdf $$ Himg HR Hin Hic with HR
  imodintro
  iunfold RestDR; iright; iexact HR

/-- I-B, I-L. Take the commit payload once at the crash, before deciding
which inode the recovered directory names. Only a surviving old file needs
a bbolt transfer. A successful replacement can discard that continuation
and still use the old payload to justify the pre-crash record. -/
theorem bkKc_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (γb : BNames) (P : BParams) (W Pk : IProp GF) (i0 J : Ino)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt gq : GName)
    (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      cmtInvKc (hG := ⟨G, atCtxD L⟩) γb P W Pk KB IC Out gic gout γt Hk Pr -∗
      backend.inoPark (hG := ⟨G, atCtxD L⟩) γb.db i0 gq -∗ token (GF := GF) γt -∗ token (GF := GF) gq ={⊤}=∗
      ∃ Dl Dn : backend.Data, KB Dl Dn ∗
        ∀ Dx : List Ino, ⌜V'.now.entry J go!"db" = some (.file i0)⌝ -∗ ⌜i0 ∉ Dx⌝ -∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
          ∃ D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗
            bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
            crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hlc #Hcr #Hinv #Htag Htok Hq
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : backend.Data, dbCrashKeepA γb.db i0 Dl Dn ∗ KB Dl Dn) ∨
      (∃ Dl Dn : backend.Data, dbFileDurCI i0 Dn ∗ KB Dl Dn))) $$ [Htok Hq Hlc]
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
    icases cmtBodyLast_forget _ _ _ _ _ _ Last $$ Hb with Hb
    iunfold cmtBodyK at Hb
    icases Hb with (⟨%Dc, %Dl, %i, Hi, Hrec, HK, -, -, -⟩ | Hsw | ⟨-, -, (⟨%Dl, %Dn, %i, Hi, Hrec, HK, -⟩ | ⟨%Dn, -, (⟨%Dl, %i, Hi, Hfd, HK⟩ | Ht)⟩)⟩)
    · imod backend.inoPark_agree γb.db i0 gq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · -- (#92 landing 2b-3 stage 2) a crash during the swap: the record or the old file durable
      icases backend.cmtSwapK_crash _ _ _ _ _ $$ Hsw with ⟨%Dl, %Dc, %i, Hi, Hrec, HK⟩
      imod backend.inoPark_agree γb.db i0 gq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      icases Hrec with (Hrec | Hfd)
      · ileft; iexists Dl, Dc; iframe HK; iapply backend.dbCrashKeepA_of _ _ _ _ $$ Hrec
      · iright; iexists Dl, Dc; iframe Hfd HK
    · imod backend.inoPark_agree γb.db i0 gq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · imod backend.inoPark_agree γb.db i0 gq _ i _ backend.inoMN_sub_cmt $$ [$Htag $Hq $Hi] with ⟨-, -, %hi⟩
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
  icases Hbody with (⟨%Dl', %Dn', Hrec, HK⟩ | ⟨%Dl', %Dn', Hfd, HK⟩)
  · imodintro
    iexists Dl', Dn'
    iframe HK
    iintro %Dx %hent %hi Hr
    icases backend.dbCrashKeepA_R _ _ _ _ $$ Hrec with ⟨%γr, Hrec, -⟩
    imod backend.dbCrash (S := Sf) (ok := Of) (has := Hf) Q (atCtxD L) (atCtxD L') γr i0 Dl' Dn' hQ Dx hi V'
        ⟨J, hent⟩ ⊤ $$ Hrec Hcr Hr with ⟨%D', %hD', Hf', Hr⟩
    imodintro
    iexists D'
    iframe Hf' Hr
    ipureintro; exact hD'
  · imodintro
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

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
