/- Lean-first (no Rocq counterpart).

**The restart store's post-handoff crash keeping the cross-generation record** (I-W; WI-2 (c), WAL lead 12): the
post-handoff arm of `walKeep_crashR_img` (`real/WalCrashW33.lean`) at `RestW := walRestWR`, additive beside it.
`storeR_crash`'s post-handoff disjunct (the store's receipt `storeDurR`, anchored at the store's history at rest and at
the member's snapshot location `sloc`), the store's record `storeRecR` and the member's conversions `walPreConvR` give
`walPreKeepR` at the lent handle (`walPreKeepR_of`), and `walKeep_crashK_imgP` the next generation's at-rest WAL with
its record.

(WAL lead 25) The pre-handoff arms building the record (ruling 1): `walRecCut` (the next generation's `walPreH` of
the kept cut certified, `walPreCertsR_owner`; the cut's dangling records, `walDangQF_extend`), `ownerCrashR` and
`storeR_crashR` (`ownerCrash`/`storeR_crash` returning `walRestRepH` with the record), and `walKeep_crashR_imgR`, the
whole crash at `RestW := walRestWR`. Not yet here: its consumer (the `RestW` switch at `memberParts`). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCrashW33
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalPreRec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalTornCert

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs walAbsOfHist SDK walLentAt walOkFrom)

section recR
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-W. (WAL lead 25) **The dangling records of an extension**: a live snapshot record of `X` above its last commit is
live in its prefix `Y` above `Y`'s (carried, `walDangQF`) or in the tail, certified (`walHistCerts` of a history the
tail is a prefix of), its index converted to the member's form. -/
theorem walDangQF_extend (cl : Cluster) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF) (γf : GName)
    (Y X T : WalHist) (hpre : Y <+: X) (hT : X.drop Y.length <+: T)
    (hc : uint.nat (walLastHS Y).Commit' ≤ uint.nat (walLastHS X).Commit') :
    walDangQF cl QF Y ∗ walHistCerts cl sd T ∗ □ (∀ j, sd j -∗ QF γf j) ⊢ walDangQF cl QF X := by
  iintro ⟨#Hq, #Hc, #Hconv⟩
  iunfold walDangQF
  imodintro
  iintro %m %al %hm
  obtain ⟨hmem, hlt⟩ := hm
  have hmem' : WalOpG.snap m al ∈ walLive (Y ++ X.drop Y.length) := by
    rw [List.prefix_iff_eq_append.1 hpre]; exact hmem
  rcases walLive_snap_append_cases hmem' with h1 | h2
  · iunfold walDangQF at Hq
    iapply Hq $$ %m %al
    ipureintro; exact ⟨h1, by omega⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h2
    have hiT : T[i]? = some (WalOpG.snap m al) := by
      obtain ⟨u, hu⟩ := hT
      rw [← hu, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi
    iunfold walHistCerts at Hc
    ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hiT $$ Hc
    iunfold walOpCert at Hv
    icases Hv with ⟨#Hs, #Hd⟩
    iframe Hs
    iexists γf
    imodintro
    iapply Hconv $$ Hd

theorem walPreRecR_toL (L2 : GooseLocalGS GF) (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF)
    (Hc : WalHist) : walPreRecR a cl QF Hc ⊢ walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) a cl QF Hc := .rfl

theorem walDangR_toL (L2 : GooseLocalGS GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walDangR cl QF Hc ⊢ walDangR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc := .rfl

theorem walSelfR_toL (L2 : GooseLocalGS GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walSelfR cl QF Hc ⊢ walSelfR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc := .rfl

/-- I-W. (WAL lead 28's scratch, ported by WAL lead 32) **The kept cut's own certificate** (`walSelfR`) of a pre-handoff
crash: a history whose server records are the cut `H.take j` is certified at it (`walPreCertsR_owner`, with the tail's
certificates restricted to the cut). -/
theorem walSelfR_cut (cl : Cluster) (QF : GName → w64 → IProp GF) (sd : w64 → IProp GF) (sl : Option GName)
    (Hs0 H : WalHist) (j : Nat) (hpre : Hs0 <+: H) (hm : walCommitMono H) (hj : Hs0.length ≤ j) :
    walDangR cl QF Hs0 ∗ storeCertsR cl sd Hs0 H ∗ walPreConvR sd sl QF ⊢ walSelfR cl QF (H.take j) := by
  iintro ⟨#Hdg, #Hcs, #Hcv⟩
  have htk : (H.take j).take Hs0.length = Hs0 := by
    rw [List.take_take, Nat.min_eq_left hj]; exact (List.prefix_iff_eq_take.1 hpre).symm
  have hHs0 : Hs0 <+: H.take j := by
    have h := List.take_prefix Hs0.length (H.take j); rwa [htk] at h
  ihave #Hcs' : storeCertsR cl sd Hs0 (H.take j) $$ []
  · iunfold storeCertsR at Hcs
    icases Hcs with ⟨%σ0, %hr, #Hsd, #Htl⟩
    iunfold storeCertsR
    iexists σ0
    iframe Hsd
    isplitr
    · ipureintro; exact hr
    rw [List.drop_take]
    iapply walHistCerts_take $$ Htl
  iunfold walSelfR
  imodintro
  iintro %H0 %he
  have h1 := walPreCertsR_owner (GF := GF) cl QF sd sl Hs0 H0 (H.take j).length (he ▸ hHs0)
    (he ▸ walCommitMono_take hm j) (hHs0.length_le)
  rw [he, List.take_length] at h1
  iapply h1
  iframe Hdg Hcs' Hcv

/-- I-W. (WAL lead 28's scratch, ported by WAL lead 32) **The at-rest crash's record**: the next generation's
pre-crash history of the directory is the files' own history (`walSelfR`), `[]`, or the old one (the old record). -/
theorem walRecRest (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (cl : Cluster)
    (QF : GName → w64 → IProp GF) (γf : GName) (Hc : WalHist) (H0 : List (WalOpG WalEnt)) :
    walPreRecR a cl QF Hc ∗ walSelfR cl QF Hc ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walPreH (W := W') a.dir H0) ∗
      (⌜walSrvHist H0 = Hc ∨ H0 = []⌝ ∨
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walPreH (W := a.W) a.dir H0)) ⊢
      walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } cl QF Hc := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨#Hrec, #Hself, #Hp0, #Hor⟩
  iapply walPreRecR_toL L2
  iunfold walPreRecR
  imodintro
  iintro %H1 #Hp1
  ihave %he := WalFs.walPreH_agree (W := W') a.dir H0 H1 $$ Hp0 Hp1
  subst he
  icases Hor with (%hor | #Ho)
  · rcases hor with hs | rfl
    · iunfold walSelfR at Hself
      iapply Hself $$ %H0 %hs
    · iapply walPreCertsR_nil _ _ γf
  · iunfold walPreRecR at Hrec
    iapply Hrec $$ %H0 Ho

/-- I-W. (WAL lead 32) **The at-rest crash of a saved WAL, keeping its history and its record**: the files at rest
cross the crash at the same history `Hc` (`walFilesK_rest_crash`), and the next generation's pre-crash history of the
directory (`walPreH_crash`, run before) is certified at `Hc` (`walRecRest`: the files' own history by `walSelfR`, `[]`,
or the old element by the old record). The saved arm of `restTransfer`. -/
theorem walRestRepH_saved_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (cl : Cluster)
    (QF : GName → w64 → IProp GF) (γf : GName) (Hc : WalHist) (md : Robust.WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      walRestRepH a Hc (.made md (c :: H) m) ∗ walPreRecR a cl QF Hc ∗ walSelfR cl QF Hc ⊢
      walRestRepH { a with W := W' } Hc (.made md (c :: H) m) ∗
        walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } cl QF Hc := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hr, #Hrec, #Hself⟩
  simp only [walRestRepH]
  icases Hr with ⟨%i, %σ, %id, %cid, HK, %hp⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  icases WalFs.walPreH_crash a.W W' a.dir i d $$ Hcs Hd Hn with ⟨Hcs, Hd, %H0, #Hp0, #Hor⟩
  have e : walSrvHist d.H = Hc := by simpa using hf.1.1
  ihave #Hor' : (⌜walSrvHist H0 = Hc ∨ H0 = []⌝ ∨ WalFs.walPreH (W := a.W) a.dir H0) $$ []
  · icases Hor with (%h0 | #Ho)
    · ileft; ipureintro
      rcases h0 with rfl | rfl
      · exact Or.inl e
      · exact Or.inr rfl
    · iright; iexact Ho
  ihave HK : walFilesK a id cid i σ Hc false $$ [Hd]
  · iunfold walFilesK
    iexists d
    iframe Hd Hn Hsy
    ipureintro; exact hf
  isplitl [Hcs HK]
  · iexists 0, σ, id, cid
    isplitl
    · iapply WalU.walFilesK_rest_crash L2 a W' id cid i σ Hc
      iframe Hcs HK
    · ipureintro; exact hp
  · iapply walRecRest L2 a W' cl QF γf Hc H0
    iframe Hrec Hself Hp0 Hor'

/-- I-W, I-S. (WAL lead 81) **`walRestRepH_saved_crash` with the member's torn flag**: the saved files at rest at
incarnation `i` cross a crash to the new generation's incarnation `0` at the same history, with their record; the flag
crosses with them, clear, or set (then the files are torn: `walFilesK_torn_crash` keeps them whole and torn at `0`). -/
theorem walRestRepHI_saved_crash (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (cl : Cluster)
    (QF : GName → w64 → IProp GF) (γf γT : GName) (i : Nat) (Hc : WalHist) (md : Robust.WalMeta) (c : StorContents)
    (H : List StorContents) (m : Nat) :
    (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashWal a.W W') ∗
      walRestRepHI a i Hc (.made md (c :: H) m) ∗ tornFlagR γT a i Hc ∗ walPreRecR a cl QF Hc ∗ walSelfR cl QF Hc ⊢
      walRestRepHI { a with W := W' } 0 Hc (.made md (c :: H) m) ∗ tornFlagR γT { a with W := W' } 0 Hc ∗
        walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } cl QF Hc := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hcs, Hr, Hfl, #Hrec, #Hself⟩
  simp only [walRestRepHI]
  icases Hr with ⟨%σ, %id, %cid, HK, %hp⟩
  iunfold walFilesK at HK
  icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
  icases WalFs.walPreH_crash a.W W' a.dir i d $$ Hcs Hd Hn with ⟨Hcs, Hd, %H0, #Hp0, #Hor⟩
  have e : walSrvHist d.H = Hc := by simpa using hf.1.1
  ihave #Hor' : (⌜walSrvHist H0 = Hc ∨ H0 = []⌝ ∨ WalFs.walPreH (W := a.W) a.dir H0) $$ []
  · icases Hor with (%h0 | #Ho)
    · ileft; ipureintro
      rcases h0 with rfl | rfl
      · exact Or.inl e
      · exact Or.inr rfl
    · iright; iexact Ho
  ihave HK : walFilesK a id cid i σ Hc false $$ [Hd]
  · iunfold walFilesK
    iexists d
    iframe Hd Hn Hsy
    ipureintro; exact hf
  ihave #Hrec' : walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } cl QF Hc $$ []
  · iapply walRecRest L2 a W' cl QF γf Hc H0
    iframe Hrec Hself Hp0 Hor'
  iframe Hrec'
  icases tornFlagR_cases γT a i Hc $$ Hfl with (Hfa | ⟨Hfa, #Ht, %hz⟩)
  · isplitl [Hcs HK]
    · iexists σ, id, cid
      isplitl
      · iapply WalU.walFilesK_rest_crash L2 a W' id cid i σ Hc
        iframe Hcs HK
      · ipureintro; exact hp
    iapply tornFlagR_clear γT _ 0 Hc $$ Hfa
  · ihave ⟨-, Hf, #Ht'⟩ := walFilesK_torn_crash a W' i id cid σ Hc $$ [Hcs HK Ht]
    · iframe Hcs HK Ht
    isplitl [Hf]
    · iexists σ, id, cid
      iframe Hf
      ipureintro; exact hp
    iunfold tornFlagR
    iexists 1
    iframe Hfa
    isplitr
    · ipureintro; omega
    iintro -
    isplitl
    · iexact Ht'
    · ipureintro; exact hz

/-- I-W. (WI-2 (c) step 2, WAL lead 25) **The record of a pre-handoff crash's kept cut** (both arms: the files at rest,
`H` the history at rest or with the drop record; the open WAL's owner, `H` its history): the next generation's
pre-crash history `H0` of the directory (`walPreH_crash`: `H` itself, `[]`, or the old generation's) is certified at
the kept cut `H.take j` (`walPreCertsR_owner`, `walPreCertsR_nil`, the old record moved up), and the cut's dangling
records are (the old carry and the tail's certificates, `walDangQF_extend`); at the next generation's local part. -/
theorem walRecCut (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (cl : Cluster)
    (QF : GName → w64 → IProp GF) (sd : w64 → IProp GF) (sl : Option GName) (Hs0 H : WalHist)
    (H0 : List (WalOpG WalEnt)) (j : Nat) (hpre : Hs0 <+: H) (hm : walCommitMono H) (hj : Hs0.length ≤ j) :
    walDangR cl QF Hs0 ∗ walPreRecR a cl QF Hs0 ∗ storeCertsR cl sd Hs0 H ∗ walPreConvR sd sl QF ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walPreH (W := W') a.dir H0) ∗
      (⌜walSrvHist H0 = H ∨ H0 = []⌝ ∨
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walPreH (W := a.W) a.dir H0)) ⊢
      walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } cl QF (H.take j) ∗
        walDangR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF (H.take j) ∗
        walSelfR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF (H.take j) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  have hlen : Hs0.length ≤ H.length := hpre.length_le
  have htk : (H.take j).take Hs0.length = Hs0 := by
    rw [List.take_take, Nat.min_eq_left hj]; exact (List.prefix_iff_eq_take.1 hpre).symm
  have hHs0 : Hs0 <+: H.take j := by
    have h := List.take_prefix Hs0.length (H.take j); rwa [htk] at h
  iintro ⟨#Hdg, #Hrec, #Hcs, #Hcv, #Hp0, #Hor⟩
  ihave #Hself := walSelfR_cut cl QF sd sl Hs0 H j hpre hm hj $$ [Hdg Hcs Hcv]
  · iframe Hdg Hcs Hcv
  isplitl
  · iapply walPreRecR_toL L2
    iunfold walPreRecR
    imodintro
    iintro %H1 #Hp1
    ihave %he := WalFs.walPreH_agree (W := W') a.dir H0 H1 $$ Hp0 Hp1
    subst he
    icases Hor with (%hor | #Ho)
    · rcases hor with hs | rfl
      · subst hs
        iapply walPreCertsR_owner cl QF sd sl Hs0 H0 j hpre hm hj
        iframe Hdg Hcs Hcv
      · iunfold walPreConvR at Hcv
        icases Hcv with ⟨%γf, -, -, -⟩
        iapply walPreCertsR_nil _ _ γf
    · iunfold walPreRecR at Hrec
      iapply walPreCertsR_mono cl QF Hs0 (H.take j) hHs0 H0
      iapply Hrec $$ %H0 Ho
  isplitl
  rotate_left
  · iapply walSelfR_toL L2 $$ Hself
  · iunfold walPreConvR at Hcv
    icases Hcv with ⟨%γf, #Hconv, -, -⟩
    iunfold storeCertsR at Hcs
    icases Hcs with ⟨%σ0, -, -, #Htl⟩
    ihave #Hq := walDangR_here cl QF Hs0 $$ Hdg
    iapply walDangR_toL L2
    iunfold walDangR
    iexists hG.goose_localGS
    imodintro
    iapply walDangQF_extend cl sd QF γf Hs0 (H.take j) (H.drop Hs0.length) hHs0 ?_ ?_
    · obtain ⟨u, hu⟩ := List.take_prefix j H
      have hl2 : Hs0.length ≤ (H.take j).length := by simp only [List.length_take]; omega
      have : H.drop Hs0.length = (H.take j).drop Hs0.length ++ u := by
        conv => lhs; rw [← hu]
        exact List.drop_append_of_le_length hl2
      rw [this]; exact List.prefix_append _ _
    · have h1 := walCommitMono_take_le (walCommitMono_take hm j) (j := Hs0.length)
        (by simp only [List.length_take]; omega)
      rwa [htk] at h1
    · iframe Hq Htl Hconv

/-- I-W. (WAL lead 25, WAL lead 81) `walRestRep_ofPrefix` with the history and the incarnation named (`walRestRepHI` at
the new generation's incarnation `0` and the kept cut `H.take j`): the files a crash leaves are at incarnation `0`. -/
theorem walRestRepHI_ofPrefix (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (H : WalHist)
    (m j : Nat) (hnz : Robust.walNz (H.take m) ≠ []) (hok : walOkFrom m H) (hj : m ≤ j ∧ j ≤ H.length) :
    (∀ σ' : StorContents, ⌜walRead (H.take j) = some σ' ∧ walCommitLe (H.take j) ∧ walCommitMono (H.take j) ∧
        walIdxLe (2 ^ 61 - 1) (H.take j) ∧ SnapPos (H.take j)⌝ -∗
      walFilesK { a with W := W' } id cid 0 σ' (H.take j) false) ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ walRead (H.take j) = some σ' ∧
          w'.contents? = some σ'⌝ ∗
        walRestRepHI { a with W := W' } 0 (H.take j) w' := by
  iintro Hf
  obtain ⟨hr', hcl', hmo', hix', hsp'⟩ := hok j hj.1 hj.2
  obtain ⟨σ', hσ'⟩ := Option.isSome_iff_exists.1 hr'
  ihave HK := Hf $$ %σ' []
  · ipureintro; exact ⟨hσ', hcl', hmo', hix', hsp'⟩
  have hmono' := Robust.walNz_take_mono H hj.1
  have hpos : 0 < (Robust.walReadsOf (H.take j)).length := by
    rw [Robust.walReadsOf_length]
    have := List.length_pos_iff.2 hnz
    omega
  obtain ⟨c, H', hcH⟩ : ∃ c H', Robust.walReadsOf (H.take j) = c :: H' := by
    cases hq : Robust.walReadsOf (H.take j) with
    | nil => rw [hq] at hpos; simp at hpos
    | cons c H' => exact ⟨c, H', rfl⟩
  iexists (.made (walMetaEnc id cid) (c :: H') (Robust.walNz (H.take j)).length), σ'
  isplitr
  · ipureintro
    refine ⟨⟨(Robust.walNz (H.take j)).length, hmono', ?_, ?_⟩, hσ', ?_⟩
    · rw [Robust.walReadsOf_length]
      exact (Robust.walNz_prefix (List.take_prefix j _)).length_le
    · rw [← hcH, Robust.walReadsOf_take]
    · simp only [Robust.WalAbs.contents?]
      rw [← hcH]
      exact Robust.walReadsOf_getLast? (by
        have h0 := List.length_pos_iff.2 hnz
        exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le h0 hmono')) hσ'
  simp only [walRestRepHI]
  iexists σ', id, cid
  iframe HK
  ipureintro
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | exact hcH.symm

/-- I-W. (WAL lead 25) `walRestRep_ofPrefix` with the history named (`walRestRepH` at the kept cut `H.take j`). -/
theorem walRestRepH_ofPrefix (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64) (H : WalHist)
    (m j : Nat) (hnz : Robust.walNz (H.take m) ≠ []) (hok : walOkFrom m H) (hj : m ≤ j ∧ j ≤ H.length) :
    (∀ σ' : StorContents, ⌜walRead (H.take j) = some σ' ∧ walCommitLe (H.take j) ∧ walCommitMono (H.take j) ∧
        walIdxLe (2 ^ 61 - 1) (H.take j) ∧ SnapPos (H.take j)⌝ -∗
      walFilesK { a with W := W' } id cid 0 σ' (H.take j) false) ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ walRead (H.take j) = some σ' ∧
          w'.contents? = some σ'⌝ ∗
        walRestRepH { a with W := W' } (H.take j) w' := by
  iintro Hf
  icases walRestRepHI_ofPrefix L2 a W' id cid H m j hnz hok hj $$ Hf with ⟨%w', %σ', %hw, Hr⟩
  iexists w', σ'
  isplitr
  · ipureintro; exact hw
  iapply (walRestRepH_iff _ _ w').2
  iexists 0; iexact Hr

/-- I-W, I-CU. (WAL lead 25, WAL lead 81) `walRestRep_ofPrefixT` with the history and the incarnation `0` named. -/
theorem walRestRepHI_ofPrefixT (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64)
    (cl : Cluster) (S0 : RaftState) (H : WalHist) (m j : Nat) (hnz : Robust.walNz (H.take m) ≠ [])
    (hok : walOkFrom m H) (hj : m ≤ j ∧ j ≤ H.length) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S0 H m ∗
      (∀ σ' : StorContents, ⌜walRead (H.take j) = some σ' ∧ walCommitLe (H.take j) ∧ walCommitMono (H.take j) ∧
        walIdxLe (2 ^ 61 - 1) (H.take j) ∧ SnapPos (H.take j)⌝ -∗
      walFilesK { a with W := W' } id cid 0 σ' (H.take j) false) ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ w'.contents? = some σ'⌝ ∗
        walRestRepHI { a with W := W' } 0 (H.take j) w' ∗
        (wal.crashImageR (GF := GF) cl S0 σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S0 σ') := by
  iintro ⟨#Ht, Hf⟩
  icases walRestRepHI_ofPrefix L2 a W' id cid H m j hnz hok hj $$ Hf with ⟨%w', %σ', %hw, Hr⟩
  iunfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie at Ht
  icases Ht $$ %j %hj with ⟨%σ0, %hσ0, #Hd⟩
  have he : σ0 = σ' := Option.some.inj (hσ0.symm.trans hw.2.1)
  subst he
  iexists w', σ0
  iframe Hr Hd
  ipureintro; exact ⟨hw.1, hw.2.2⟩

/-- I-W, I-CU. (WAL lead 25) `walRestRep_ofPrefixT` with the history named. -/
theorem walRestRepH_ofPrefixT (L2 : GooseLocalGS GF) (a : WalA GF) (W' : WalFs.WalGS GF) (id cid : w64)
    (cl : Cluster) (S0 : RaftState) (H : WalHist) (m j : Nat) (hnz : Robust.walNz (H.take m) ≠ [])
    (hok : walOkFrom m H) (hj : m ≤ j ∧ j ≤ H.length) :
    Perennial.EtcdGrove.etcd_dist.Robust.keepTie (GF := GF) cl S0 H m ∗
      (∀ σ' : StorContents, ⌜walRead (H.take j) = some σ' ∧ walCommitLe (H.take j) ∧ walCommitMono (H.take j) ∧
        walIdxLe (2 ^ 61 - 1) (H.take j) ∧ SnapPos (H.take j)⌝ -∗
      walFilesK { a with W := W' } id cid 0 σ' (H.take j) false) ⊢
      ∃ w' σ', ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ w'.contents? = some σ'⌝ ∗
        walRestRepH { a with W := W' } (H.take j) w' ∗
        (wal.crashImageR (GF := GF) cl S0 σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S0 σ') := by
  iintro ⟨#Ht, Hf⟩
  icases walRestRepH_ofPrefix L2 a W' id cid H m j hnz hok hj $$ Hf with ⟨%w', %σ', %hw, Hr⟩
  iunfold Perennial.EtcdGrove.etcd_dist.Robust.keepTie at Ht
  icases Ht $$ %j %hj with ⟨%σ0, %hσ0, #Hd⟩
  have he : σ0 = σ' := Option.some.inj (hσ0.symm.trans hw.2.1)
  subst he
  iexists w', σ0
  iframe Hr Hd
  ipureintro; exact ⟨hw.1, hw.2.2⟩

/-- I-W, I-R. (WI-2 (c) step 2, WAL lead 25) **`ownerCrash` with the record**: the owner's crash before the handoff
gives the next generation's at-rest representation at the kept cut `H.take j` (`walRestRepH`) with its record
(`walPreRecR`, `walDangR`: `walRecCut` from the next generation's `walPreH`, `walHistH_preCrash`). -/
theorem ownerCrashR [StorageModel GF] [go_etcd_io.raft.v3.Assumptions] [CrashGS GF]
    (L2 : GooseLocalGS GF) (h : WalH GF) (W' : WalFs.WalGS GF)
    (γs γw : GName) (cl : Cluster) (sd : w64 → IProp GF) (sl : Option GName) (QF : GName → w64 → IProp GF)
    (nid id cid : w64) (S : RaftState)
    (Hs0 H : WalHist) (m : Nat) (E : CoPset) (hE : ↑walHistKN ⊆ E) (hC : ↑srvClusterN ⊆ E)
    (hmd : h.md = walMetaEnc id cid) (hok : walRestOkR Hs0 h.md H m (walAbsOfHist h.md H m)) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ walHistInvK h γs (walAbsPartK γw h.md) -∗ walHistShK γs (1 : Qp).half H -∗
      Perennial.EtcdGrove.etcd_dist.Robust.keepTie cl S H m -∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc m -∗
      WalFs.walCrashWal h.W W' -∗
      walDangR cl QF Hs0 -∗ walPreRecR h.toWalA cl QF Hs0 -∗ storeCertsR cl sd Hs0 H -∗ walPreConvR sd sl QF -∗
      isCluster cl srvClusterN -∗ nodeVacant cl nid -∗ raftState cl nid S ={E}=∗
      walHistShK γs (1 : Qp).half H ∗ nodeVacant cl nid ∗
      ∃ w' σ' S', ⌜Robust.walAbsCrash (walAbsOfHist h.md H m) w' ∧ w'.contents? = some σ'⌝ ∗
        (∃ Hc : WalHist, walRestRepH { h.toWalA with W := W' } Hc w' ∗
          walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { h.toWalA with W := W' } cl QF Hc ∗
          walDangR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc ∗
          walSelfR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc) ∗
        raftState cl nid S' ∗ wal.crashImageR cl S' σ' := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro #Hinv Hsh #Htie #Hsy Hcs #Hdg #Hrec #Hct #Hcv #Hcl Hv HS
  have hmH : walCommitMono H := by
    have := (hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)).2.2.1
    rwa [List.take_length] at this
  ihave #Hacc := walHistInvK_acc h γs (walAbsPartK γw h.md) cl sd Hs0.length
    (walAbPairOk_part γw h.md) $$ Hinv
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨-, -, #Hacc, -⟩
  imod Hacc $$ %E %H %(iprop(∃ w' σ',
    ⌜Robust.walAbsCrash (walAbsOfHist (walMetaEnc id cid) H m) w' ∧ w'.contents? = some σ'⌝ ∗
    (∃ Hc : WalHist, walRestRepH { h.toWalA with W := W' } Hc w' ∗
      walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { h.toWalA with W := W' } cl QF Hc ∗
      walDangR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc ∗
          walSelfR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc) ∗
    (wal.crashImageR (GF := GF) cl S σ' ∨ Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf cl S σ')))
    %hE Hsh [Hcs] with ⟨Hsh, %w', %σ', %hw, Hrest, Himage⟩
  · iintro Hr
    icases walHistH_preCrash h W' H $$ [Hcs Hr] with ⟨Hcs, Hr, %H0, #Hp0, #Hor⟩
    · iframe Hcs Hr
    icases Robust.walHistH_crashK h W' H m id cid hmd $$ [Hcs Hr] with ⟨Hr, %j, %hj, Hf⟩
    · iframe Hcs Hr Hsy
    imodintro
    iframe Hr
    icases walRestRepH_ofPrefixT L2 h.toWalA W' id cid cl S H m j hok.2.2.1 hok.2.1 hj $$ [Hf] with
      ⟨%w', %σ', %hw, Hrep, Him⟩
    · iframe Htie Hf
    icases walRecCut L2 h.toWalA W' cl QF sd sl Hs0 H H0 j hok.2.2.2.2.1 hmH
      (by have := hok.2.2.2.2.2; omega) $$ [] with ⟨#Hr2, #Hd2, #Hs2⟩
    · iframe Hdg Hrec Hct Hcv Hp0 Hor
    iexists w', σ'
    iframe Him
    isplitr
    · ipureintro; exact hw
    iexists H.take j
    iframe Hrep Hr2 Hd2 Hs2
  imod Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf_crash raftBootFixC_law cl nid S σ' E hC $$ Hcl Hv HS Himage with ⟨Hv, %S', HS, Himg⟩
  imodintro
  iframe Hsh Hv
  iexists w', σ', S'
  iframe Hrest HS Himg
  ipureintro; rw [hmd]; exact hw

/-- I-W, I-R. (WI-2 (c) step 2, WAL lead 25) **`storeR_crash` with the record**: the pre-handoff disjunct's continuation
gives the next generation's at-rest representation with its history named and its record (`walRecCut`): the files arm
from `walPreH_crash` at the kept files, the owner arm from `ownerCrashR`. The store's record (`storeRecR`: the at-rest
history's record and dangling records) and the member's conversions (`walPreConvR`) are its new premises; the
post-handoff disjunct is `storeR_crash`'s. (WAL lead 81) Each arm also gives the member's torn flag for the next
generation, at the names the store's record binds (`tornNmR`): clear after the handoff (`storeFlagR_handed`), and before
it at the next generation's incarnation of the files at rest (`tornFlagR`), set when it was set (the files are at rest,
`H = Hs0`, and torn: `walFilesK_torn_crash` keeps them whole) and clear otherwise. -/
theorem storeR_crashR [StorageModel GF] [go_etcd_io.raft.v3.Assumptions] [CrashGS GF]
    (L2 : GooseLocalGS GF) (a : WalA GF) (γw : GName) (cl : Cluster) (nid : w64)
    (sd : w64 → IProp GF) (sloc : Option GName) (QF : GName → w64 → IProp GF) (E : CoPset)
    (hW : ↑walStoreRN ⊆ E) (hE : ↑walHistKN ⊆ E) (hC : ↑srvClusterN ⊆ E) :
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W;
    ⊢ storeInvR a γw cl nid sd sloc -∗ token (GF := GF) (WalU.auxOf γw).1 -∗
      crashed (hC := hG.goose_localGS.goose_crashGS) -∗ £ 1 -∗ storeRecR a γw cl QF -∗ walPreConvR sd sloc QF ={E}=∗
      WalFs.walCrashTok ∗ ∃ γT γm : GName, tornNmR γw γT γm ∗ ((□ allocatedR γw ∗
          (∃ Hs0 : WalHist, histAtR γw Hs0 ∗ storeDurR a γw cl nid sd cl.bootLen (storeAnchorR Hs0 nid sloc)) ∗
          monoNatAuthOwn γT 1 0) ∨
        ∃ (Hs0 H : WalHist) (md : Robust.WalMeta) (m : Nat),
          ⌜walRestOkR Hs0 md H m (walAbsOfHist md H m)⌝ ∗
          bootPendingR γw cl nid Hs0 md ∗ storeCertR cl sd (walAbsOfHist md H m) ∗
          ∀ W' : WalFs.WalGS GF, WalFs.walCrashWal a.W W' -∗
            isCluster cl srvClusterN -∗ nodeVacant cl nid ={E}=∗
            nodeVacant cl nid ∗ ∃ w' σ' S',
              ⌜Robust.walAbsCrash (walAbsOfHist md H m) w' ∧ w'.contents? = some σ'⌝ ∗
              (∃ (Hc : WalHist) (i : Nat), walRestRepHI { a with W := W' } i Hc w' ∗ tornFlagR γT { a with W := W' } i Hc ∗
                walPreRecR (hG := ⟨hG.goose_globalGS, L2⟩) { a with W := W' } cl QF Hc ∗
                walDangR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc ∗
          walSelfR (hG := ⟨hG.goose_globalGS, L2⟩) cl QF Hc) ∗
              raftState cl nid S' ∗ wal.crashImageR cl S' σ') := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro #Hinv Htk #Hcr Hlc #Hsrec #Hcv
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with (Hb | ⟨-, Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  imod Hclose $$ [Htk] with -
  · inext; iright; iframe Hcr Htk
  iunfold storeCoreR at Hb
  icases Hb with ⟨%p, %Hs0, %S, %γs, %id, %cid, %H, %m, Hb, #Hown, HR⟩
  iunfold storeCoreTR at Hb
  icases Hb with ⟨Hrep, #Hsr, -, Hct, -⟩
  iunfold storeCtR at Hct
  icases Hct with ⟨Hct, Hfl⟩
  icases storeFlagR_cases a γw p Hs0 H $$ Hfl with ⟨%γT, %γm, #Hnm, Hfl⟩
  imodintro
  iframe Hct
  iexists γT, γm
  iframe Hnm
  iunfold storeRaftR at HR
  icases HR with (⟨HS, Hpre⟩ | ⟨%hp2, #Ha, Hd⟩)
  rotate_left
  · ileft; iframe Ha
    isplitl [Hd]
    · iexists Hs0; iframe Hd
      iapply histSR_histAtR γw Hs0 S $$ Hsr
    icases Hfl with (Hfa | ⟨-, %hf1, -⟩)
    · iexact Hfa
    · exact absurd hf1.1 hp2
  iunfold storePreR at Hpre
  icases Hpre with ⟨Hp, Hsh, #Ht, #Hcer, %hok⟩
  iunfold storeRecR at Hsrec
  icases Hsrec with ⟨%Hs1, #Hat1, #Hrec, #Hdg⟩
  ihave #Hat := histSR_histAtR γw Hs0 S $$ Hsr
  ihave %he := histAtR_agree γw Hs1 Hs0 $$ Hat1 Hat
  subst Hs1
  have hmH : walCommitMono H := by
    have := (hok.2.1 H.length hok.2.2.2.1 (Nat.le_refl _)).2.2.1
    rwa [List.take_length] at this
  iright
  iexists Hs0, H, (walMetaEnc id cid), m
  isplitr
  · ipureintro; exact hok
  iframe Hp
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%σ, %dr, %hp, HK, -, -, #Hcert⟩ | ⟨%hp, #Hcert⟩)
  all_goals
    iframe Hcert
    iintro %W' Hcs #Hcl Hv
  · obtain ⟨-, rfl, rfl, hdn⟩ := hp
    iunfold walFilesK at HK
    icases HK with ⟨%d, Hd, #Hn, #Hsy, %hf⟩
    icases WalFs.walPreH_crash a.W W' a.dir p.1 d $$ Hcs Hd Hn with ⟨Hcs, Hd, %H0, #Hp0, #Hor⟩
    have e := hf.1.1
    ihave #Hor' : (⌜walSrvHist H0 = (if dr then walRestartHist Hs0 else Hs0) ∨ H0 = []⌝ ∨
        WalFs.walPreH (W := a.W) a.dir H0) $$ []
    · icases Hor with (%h0 | #Ho)
      · ileft; ipureintro
        rcases h0 with rfl | rfl
        · exact Or.inl e
        · exact Or.inr rfl
      · iright; iexact Ho
    ihave HK : walFilesK a id cid p.1 σ Hs0 dr $$ [Hd]
    · iunfold walFilesK
      iexists d
      iframe Hd Hn Hsy
      ipureintro; exact hf
    icases Hfl with (Hfa | ⟨Hfa, %hf1, #Htn⟩)
    · -- the flag clear: any crash of the files, the flag clear at the next generation's incarnation
      icases walFilesK_crashP a W' id cid p.1 σ Hs0 dr $$ [Hcs HK] with ⟨%j, %hj, Hf⟩
      · iframe Hcs HK
      icases walRestRepHI_ofPrefixT L2 a W' id cid cl S _ Hs0.length j hok.2.2.1 hok.2.1 hj $$
        [Hf] with ⟨%w', %σ', %hw, Hrest, Himg⟩
      · iframe Ht Hf
      icases walRecCut L2 a W' cl QF sd sloc Hs0 _ H0 j hok.2.2.2.2.1 hmH hj.1 $$ [] with ⟨#Hr2, #Hd2, #Hs2⟩
      · iframe Hdg Hrec Hcer Hcv Hp0 Hor'
      imod Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf_crash raftBootFixC_law cl nid S σ' E hC $$ Hcl Hv HS Himg with ⟨Hv, %S', HS, Himg⟩
      imodintro
      iframe Hv
      iexists w', σ', S'
      iframe HS Himg
      isplitr
      · ipureintro; exact hw
      iexists _, 0
      iframe Hrest Hr2 Hd2 Hs2
      iapply tornFlagR_clear γT _ 0 _ $$ Hfa
    · -- the flag set: the files are at rest (no drop record) and torn, so the crash keeps them whole and torn
      have hdr : dr = false := by
        cases dr
        · rfl
        · exfalso
          have h1 := congrArg List.length hf1.2.1
          simp [walRestartHist, hdn rfl] at h1
      subst hdr
      have htk : (if false = true then walRestartHist Hs0 else Hs0).take Hs0.length = Hs0 := by simp
      have hr0 : walRead Hs0 = some σ := by have := hf.1.2.1; simpa using this
      ihave ⟨-, Hf, #Htn'⟩ := walFilesK_torn_crash a W' p.1 id cid σ Hs0 $$ [Hcs HK Htn]
      · iframe Hcs HK Htn
      icases walRestRepHI_ofPrefixT L2 a W' id cid cl S _ Hs0.length Hs0.length hok.2.2.1 hok.2.1
        ⟨Nat.le_refl _, by simp⟩ $$ [Hf] with ⟨%w', %σ', %hw, Hrest, Himg⟩
      · iframe Ht
        iintro %σ1 %hσ1
        rw [htk] at hσ1 ⊢
        have e1 : σ1 = σ := Option.some.inj (hσ1.1.symm.trans hr0)
        subst e1
        iexact Hf
      icases walRecCut L2 a W' cl QF sd sloc Hs0 _ H0 Hs0.length hok.2.2.2.2.1 hmH (Nat.le_refl _) $$ [] with
        ⟨#Hr2, #Hd2, #Hs2⟩
      · iframe Hdg Hrec Hcer Hcv Hp0 Hor'
      imod Perennial.EtcdGrove.etcd_dist.Robust.bootFixOf_crash raftBootFixC_law cl nid S σ' E hC $$ Hcl Hv HS Himg with ⟨Hv, %S', HS, Himg⟩
      imodintro
      iframe Hv
      iexists w', σ', S'
      iframe HS Himg
      isplitr
      · ipureintro; exact hw
      iexists _, 0
      iframe Hrest Hr2 Hd2 Hs2
      rw [htk]
      iunfold tornFlagR
      iexists 1
      iframe Hfa
      isplitr
      · ipureintro; omega
      iintro -
      isplitl
      · iexact Htn'
      · ipureintro; exact hf1.2.2
  · iunfold storeOwnerR at Hown
    icases Hown with (%hno | ⟨%h, %he, #Hsy, #Hinv⟩)
    · exact absurd hno hp.1
    obtain ⟨rfl, rfl⟩ := he
    have hmd := hp.2 h.γ.inc h.γh h.md rfl
    rw [← hmd] at hok
    imod ownerCrashR L2 h W' γs γw cl sd sloc QF nid id cid S Hs0 H m E hE hC hmd hok $$
      Hinv Hsh Ht Hsy Hcs Hdg Hrec Hcer Hcv Hcl Hv HS with
        ⟨-, Hv, %w', %σ', %S', %hw, ⟨%Hc, Hrest, #Hr2, #Hd2, #Hs2⟩, HS, Himg⟩
    icases Hfl with (Hfa | ⟨-, %hf1, -⟩)
    rotate_left
    · exact absurd hf1.1 hp.1
    icases (walRestRepH_iff _ Hc w').1 $$ Hrest with ⟨%i, Hrest⟩
    imodintro
    iframe Hv
    iexists w', σ', S'
    iframe HS Himg
    isplitr
    · ipureintro; rw [← hmd]; exact hw
    iexists Hc, i
    iframe Hrest Hr2 Hd2 Hs2
    iapply tornFlagR_clear γT _ i Hc $$ Hfa

end recR

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W, I-R) **The post-handoff crash with the record**: from `storeR_crash`'s post-handoff disjunct (its crash
token, the anchored receipt), the store's record and the member's conversions, `walKeep_crashK_imgP`'s crash: the
next generation's at-rest WAL with its record (`walRestWR`), saved at the member's boot. -/
theorem walKeep_crashR_postR (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (a : WalA GF) (γw γb : GName) (x : CrashNames) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (sloc : Option GName) (WLb : Nat → IProp GF) (QF : GName → w64 → IProp GF) (HN : IProp GF) (γT : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvAnyStor (GF := GF);
    walKeep_crash.spec (skelK (GF := GF) cl) (SDK sd) WLb HN
      iprop(WalU.walAreaKeepU ℓ a ∗ storeBindR γw γb x ∗ isCluster cl srvClusterN ∗ (□ ∀ j, WLb j -∗ rnCommitLb γb j) ∗
        storeRecR a γw cl QF ∗ walPreConvR sd sloc QF)
      iprop((letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok) ∗
        monoNatAuthOwn γT 1 0 ∗ nodeCrashTok cl id x ∗
        ∃ Hs0 : WalHist, histAtR γw Hs0 ∗ storeDurR a γw cl id sd cl.bootLen (storeAnchorR Hs0 id sloc))
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(walRestWM (hG := ⟨G, atCtx L'⟩) ℓ cl QF γT w ∗ ⌜savedBootR cl id w⌝)) (raftProtoX cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : CrashGS GF := (atCtx L).goose_crashGS
  letI := srvAnyStor (GF := GF)
  iintro ⟨#Hkp, #Hbind, #Hcl, #Hconvert, #Hrec, #Hcv⟩ ⟨Hct, Hfa, Hnode, %Hs0, #Hat, Hd⟩ HCW #Hcr
  ihave #Hsh : Fs.osSharedInv (L := atCtx L) a.R $$ []
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.walAreaInv_shared L a (a.has.sem_eq.symm.trans Hf.sem_eq)
    iunfold WalU.walAreaKeepU at Hkp
    icases Hkp with ⟨-, #Hai⟩
    iexact Hai
  iunfold storeDurR at Hd
  icases Hd with ⟨%asm, %γn, %νk, %h, %md, %Hp, %n, %he, #Hbind', #Hdur, #Hhand, Htk, Hstop, #Hsyn, #Hlb, Hlc, #Hboot⟩
  ihave %he' := storeBindR_agree γw γb νk.γc x νk.x $$ Hbind Hbind'
  obtain ⟨rfl, rfl⟩ := he'
  obtain ⟨rfl, rfl, rfl, hrk, hn, ⟨hsl, hnz, hanc, hb⟩, cid, hmd⟩ := he
  subst hsl
  have hk := walKeep_crashK_imgP L L' ℓ Q hQ V' γn id νk h 1 (rnCommitLb νk.γc) QF (fun _ => by iintro H; iexact H)
  unfold walKeep_crash.spec at hk
  imod hk $$ [] [Hlc Htk Hnode Hstop Hct] HCW Hcr with
    ⟨%w, %w', %C, %A, %hok, #HC, #HA, #Hlaw, -, ⟨Hr, %hmeta⟩, HX, HD⟩
  · iframe Hdur Hcl
    iexists γw, md
    iframe Hhand
    ipureintro; exact hrk
  · iframe Hlc Htk Hnode Hstop
    iintro _
    imodintro
    isplitl
    · iunfold walLentImgK
      iframe Hkp Hct Hsh
      isplitl
      · iunfold walLentAt
        isplitl
        · iexists n, Hp
          iframe Hsyn Hlb
          ipureintro; exact ⟨hn, List.length_pos_iff.2 hnz⟩
        · ipureintro; exact ⟨rfl, id, cid, hmd⟩
      · ipureintro; exact Nat.le_refl _
    · iapply walPreKeepR_of h.toWalA γw γn.cl QF h γn id νk νk.sd (γn.snapLoc id) rfl rfl rfl rfl Hs0 Hp n hanc
      iframe Hrec Hat Hlb Hsyn Hcv
  ihave %hBoot := Hlaw $$ %γn.cl.bootLen Hboot
  have hsaved : savedBootR γn.cl id w' := by
    intro σ hσ
    refine ⟨?_, ?_⟩
    · obtain ⟨H, m, rfl⟩ := hmeta
      exact ⟨cid, hmd⟩
    · exact walBoot_le (Perennial.EtcdGrove.Skel.Model.WOk_crash hok.2.1 hok.2.2) hσ
        (Perennial.EtcdGrove.Skel.Model.walDurCommitGe_crash hok.2.2 hBoot.1)
  imodintro
  iexists w, w', C, A
  iframe HC HA HX HD
  isplitr
  · ipureintro; exact hok
  isplitr
  rotate_left
  · isplitr
    · imodintro; iintro -; ipureintro; exact hBoot.2 hb
    isplitl [Hr Hfa]
    · iapply walRestWM_of_R L' ℓ _ QF γT _ $$ [Hr Hfa]
      iframe Hr Hfa
    ipureintro; exact hsaved
  imodintro
  iintro %j Hj
  iapply Hlaw $$ %j
  iapply Hconvert $$ %j Hj

#print axioms walKeep_crashR_postR
/-- (I-W, I-R) (WI-2 (c) step 3, WAL lead 25; lead 20's signature, #92 7676254977) **The restart store's crash with
the record**: `walKeep_crashR_img` at `RestW := walRestWR` (the next generation's at-rest WAL with its record), its
`WK` with the store's record and the member's conversions. Post-handoff: `walKeep_crashR_postR`. Pre-handoff:
`storeR_crashR`'s representation and record, at the area `walU_crashAreaR` gives back. -/
theorem walKeep_crashR_imgR (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist)
    (a : WalA GF) (γw γb : GName) (x : CrashNames) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (sloc : Option GName) (WLb : Nat → IProp GF) (QF : GName → w64 → IProp GF) (HN : IProp GF) (γT : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvAnyStor (GF := GF);
    walKeep_crash.spec (skelK (GF := GF) cl) (SDK sd) WLb HN
      iprop(storeInvR a γw cl id sd sloc ∗ WalU.walAreaKeepU ℓ a ∗ storeBindR γw γb x ∗
        isCluster cl srvClusterN ∗ (□ ∀ j, WLb j -∗ rnCommitLb γb j) ∗
        storeRecR a γw cl QF ∗ walPreConvR sd sloc QF ∗ (∃ γm, tornNmR γw γT γm))
      iprop(£ 1 ∗ token (WalU.auxOf γw).1 ∗ nodeCrashTok cl id x)
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(walRestWM (hG := ⟨G, atCtx L'⟩) ℓ cl QF γT w ∗ ⌜savedBootR cl id w⌝)) (raftProtoX cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : CrashGS GF := (atCtx L).goose_crashGS
  letI := srvAnyStor (GF := GF)
  iintro ⟨#Hi, #Hkp, #Hbind, #Hcl, #Hconvert, #Hrec, #Hcv, %γm0, #Hnm0⟩ ⟨Hlc, Htk, Hnode⟩ HCW #Hcr
  ihave #Hsh : Fs.osSharedInv (L := atCtx L) a.R $$ []
  · iapply Perennial.EtcdGrove.etcd_dist.Robust.walAreaInv_shared L a (a.has.sem_eq.symm.trans Hf.sem_eq)
    iunfold WalU.walAreaKeepU at Hkp
    icases Hkp with ⟨-, #Hai⟩
    iexact Hai
  imod storeR_crashR (atCtx L') a γw cl id sd sloc QF ⊤ CoPset.subseteq_top CoPset.subseteq_top
    CoPset.subseteq_top $$ Hi Htk Hcr Hlc Hrec Hcv with ⟨Hct, %γT', %γm', #Hnm, (⟨-, Hpost, Hfa⟩ | Hpre)⟩
  all_goals ihave %hnm := tornNmR_agree γw γT γT' γm0 γm' $$ Hnm0 Hnm
  all_goals obtain ⟨rfl, rfl⟩ := hnm
  · have hk := walKeep_crashR_postR L L' ℓ Q hQ V' a γw γb x cl id sd sloc WLb QF HN γT
    unfold walKeep_crash.spec at hk
    iapply hk $$ [] [Hct Hnode Hpost Hfa] HCW Hcr
    · iframe Hkp Hbind Hcl Hconvert Hrec Hcv
    · iframe Hct Hnode Hpost Hfa
  · icases Hpre with ⟨%Hs0, %H, %md, %m, %hok, Hp, #Hcert, Hcb⟩
    iunfold bootPendingR at Hp
    icases Hp with ⟨Hp, %hboot⟩
    iunfold storePendingR at Hp
    icases Hp with ⟨-, %γb', %x', #Hbind', Hb⟩
    ihave %he := storeBindR_agree γw γb γb' x x' $$ Hbind Hbind'
    obtain ⟨rfl, rfl⟩ := he
    imod rnCommit_freeze γb _ $$ Hb with #Hf
    imod nodeCrash cl srvClusterN id x ⊤ CoPset.subseteq_top $$ Hcl Hcr Hnode with Hv
    icases HCW with ⟨Hrest, #Hos⟩
    imod WalU.walU_crashAreaR L L' ℓ Q hQ V' a.R a $$ Hkp Hct Hcr Hos Hsh Hrest with ⟨Hin, %W', Hcw, Har⟩
    imod Hcb $$ %W' Hcw Hcl Hv with ⟨Hv, %w', %σ', %S', %hw, ⟨%Hc, %i, Hr, Hfl, #Hr2, #Hd2, #Hs2⟩, HS, Himg⟩
    iunfold storeCertR at Hcert
    icases Hcert with ⟨%C, %A, #HC, %hW, #HA⟩
    imodintro
    iexists (walAbsOfHist md H m), w', C, A
    isplitr
    · ipureintro
      refine ⟨?_, hW, walOf_crash hw.1⟩
      simp [walAbsOfHist]
    rw [show (skelK (GF := GF) cl).Clb C = skelClb cl C from rfl]
    iframe HC HA
    isplitr
    · imodintro
      iintro %j Hj
      ihave #Hlb := Hconvert $$ %j Hj
      ihave %hle := rnCommitFrozen_lb γb _ j $$ Hf Hlb
      ipureintro
      exact ⟨walRestOkR_durCommitGe_law_holds _ _ _ _ _ _ hok hle,
        fun _ => walRestOkR_syncedPos_law_holds _ _ _ _ _ hok⟩
    isplitr
    · iintro !> -; ipureintro; exact walRestOkR_syncedPos_law_holds _ _ _ _ _ hok
    isplitl [Har Hr Hfl]
    · isplitl
      · iunfold walRestWM
        iexists { a with W := W' }, Hc, i
        iframe Har Hr
        isplitl [Hfl]
        · iExactEq Hfl; rfl
        iintro -
        isplitl
        · iexact Hr2
        isplitl
        · iexact Hd2
        · iexact Hs2
      ipureintro
      intro σ hσ
      have hc := walOf_crash hw.1
      refine ⟨?_, walBoot_le (Perennial.EtcdGrove.Skel.Model.WOk_crash hW hc) hσ
        (Perennial.EtcdGrove.Skel.Model.walDurCommitGe_crash hc
          (walRestOkR_durCommitGe_law_holds _ _ _ _ _ _ hok hboot.2))⟩
      obtain ⟨_, _, _, he⟩ := hw.1
      rw [he]
      exact hboot.1
    isplitl [HS Hv Himg]
    · iapply raftProtoX_of_durAt (S := S') hw.2
      iunfold raftDurAt
      iframe HS Hv Himg
    iexists a.R
    iexact Hin

#print axioms walKeep_crashR_imgR
end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
