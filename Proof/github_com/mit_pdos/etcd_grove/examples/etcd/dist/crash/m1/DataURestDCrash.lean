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

/-- I-B, I-L. Crash at the file currently owned by the member. The
opening inode stays fixed through any number of defragmentations.
The directory recovery proof chooses whether to use this continuation. -/
theorem bkKc_crash_current (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (tt : Bool)
    (V' : Hist) (γb : BNames) (P : BParams) (W Pk Pkh : IProp GF) (opened i0 J : Ino)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt gq : GName)
    (Hk : backend.Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (nec : FsNoErrAll) :
    ⊢ £ 1 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      cmtInvKcH (hG := ⟨G, atCtxD L⟩) γb P W Pk Pkh Pr KB IC Out gic gout γt Hk -∗
      backend.inoHold (hG := ⟨G, atCtxD L⟩) γb.db opened gq i0 -∗ token (GF := GF) γt ={⊤}=∗
      ∃ Dl Dn : backend.Data, KB Dl Dn ∗
        ∀ Dx : List Ino, ⌜V'.now.entry J go!"db" = some (.file i0)⌝ -∗ ⌜i0 ∉ Dx⌝ -∗
          crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) Dx tt V' ={⊤}=∗
          ∃ D' : backend.Data, ⌜D' = Dl ∨ D' = Dn⌝ ∗
            bbolt.fileHoldsMDurCI (hG := ⟨G, atCtxD L'⟩) i0 D' ∗
            crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) (i0 :: Dx) tt V' := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  have hfs' := backend.theFs_eq GF (S := Sf) (ok := Of) (has := Hf) (ne := nec)
  iintro Hlc #Hcr #Hinv Hq Htok
  ihave Hbody : iprop(|={⊤}=> ((∃ Dl Dn : backend.Data, dbCrashKeepA γb.db i0 Dl Dn ∗ KB Dl Dn) ∨
      (∃ Dl Dn : backend.Data, dbFileDurCI i0 Dn ∗ KB Dl Dn))) $$ [Htok Hq Hlc]
  · iunfold cmtInvKcH at Hinv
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
    · imod backend.inoHold_agree γb.db opened gq i0 _ i _ backend.inoMN_sub_cmt $$ [$Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dc
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · -- (#92 landing 2b-3 stage 2) a crash during the swap: the record or the old file durable
      icases backend.cmtSwapK_crash _ _ _ _ _ $$ Hsw with ⟨%Dl, %Dc, %i, Hi, Hrec, HK⟩
      imod backend.inoHold_agree γb.db opened gq i0 _ i _ backend.inoMN_sub_cmt $$ [$Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      icases Hrec with (Hrec | Hfd)
      · ileft; iexists Dl, Dc; iframe HK; iapply backend.dbCrashKeepA_of _ _ _ _ $$ Hrec
      · iright; iexists Dl, Dc; iframe Hfd HK
    · imod backend.inoHold_agree γb.db opened gq i0 _ i _ backend.inoMN_sub_cmt $$ [$Hq $Hi] with ⟨-, -, %hi⟩
      subst hi
      imod Hclose $$ [Htok] with -
      · inext; iright; iframe Hcr Htok
      imodintro
      ileft
      iexists Dl, Dn
      iframe HK; iapply backend.dbCrashKeep_A _ _ _ _ $$ Hrec
    · imod backend.inoHold_agree γb.db opened gq i0 _ i _ backend.inoMN_sub_cmt $$ [$Hq $Hi] with ⟨-, -, %hi⟩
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
