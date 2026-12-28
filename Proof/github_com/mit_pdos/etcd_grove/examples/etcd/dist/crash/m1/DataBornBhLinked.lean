/- Lean-first (no Rocq counterpart).

**Discharge W02 `walU.backendHard.spec` at `FDB` (`bootstrapBackend(cfg, true)` beside a torn/hard-stop
first-start WAL)** (I-W, I-B, I-F, I-L; 2026-12-13):

Splits on `bkPreImageU D0`:
* **Case 1 (`bkPreImageU D0`, stage `n = 0`):** reuses `bootstrapBackend.wp_proofVse` (`BootstrapBackendVse.lean`),
  `openCertB_bootOpenLawL` (`OpenCertLaw.lean`), and `WalU.walHardU_vse` (`WalUHardVse.lean`).
* **Case 2 (`¬ bkPreImageU D0`, stage `n = 1`):** `bornEntryHard` bumps `g.γb` from `n < 2` to `1` (`bootOpened g.γb`)
  with `BornPh.rest (some (js, hs, hs)) none none none true`, making `n = 0 → preCreateB _` vacuous;
  `bootstrapBackend.wp_proofHard` (`BootstrapBackendHard.lean`) preserves `hardEqData`, transferring `dbCertP`
  and `Img` across every commit (`dbCertP_hard_transfer`, `kbStageB_hard_step`), and returns `WalU.walHardBU`.

Linking tier: imports `BootstrapBackendVse` and `BootstrapBackendHard` (linked in `RealWalkLinked.lean`). -/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVse
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendHard
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardVse
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUInst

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
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)

section pure
variable [GooseExts]

theorem hardEqData_symm {P : BParams} {D0 S : Data} {m0 : MetaCI}
    (hm0 : metaIs D0 m0) (hV : P.VK = true → backend.hvWfD P D0) (h : hardEqData P D0 S m0) : hardEqData P S D0 m0 :=
  ⟨fun k => (h.1 k).symm, h.2.1.symm, h.2.2.1.symm, hm0, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, hV⟩

theorem hardEqData_of_same {P : BParams} {D0 Dn S : Data} {m0 : MetaCI}
    (hDn : hardEqData P D0 Dn m0) (hS : hardEqData P D0 S m0) : hardEqData P Dn S m0 :=
  ⟨fun k => (hS.1 k).trans (hDn.1 k).symm, hS.2.1.trans hDn.2.1.symm, hS.2.2.1.trans hDn.2.2.1.symm,
    hS.2.2.2.1, hS.2.2.2.2.1.trans hDn.2.2.2.2.1.symm, hS.2.2.2.2.2.1.trans hDn.2.2.2.2.2.1.symm, hS.2.2.2.2.2.2⟩

private theorem metaIdx_of_metaIs' {D : Data} {m : MetaCI} (h : metaIs D m) : metaIdx D = m.1 := by
  unfold metaIdx
  rw [h.1]
  unfold encMeta
  by_cases h0 : m.1 = W64 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hl : (u64Be m.1).length = 8 := u64Be_length m.1
    rw [List.take_of_length_le (by omega), beToU64_u64Be]

theorem metaTermOf_of_metaIs {D : Data} {m : MetaCI} (h : metaIs D m) : metaTermOf D = m.2 := by
  unfold metaTermOf
  rw [h.2]
  unfold encMeta
  by_cases h0 : m.2 = W64 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hl : (u64Be m.2).length = 8 := u64Be_length m.2
    rw [List.take_of_length_le (by omega), beToU64_u64Be]

theorem metaTermOf_of_encMeta {D : Data} {t : w64}
    (h : dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t) : metaTermOf D = t := by
  unfold metaTermOf
  rw [h]
  unfold encMeta
  by_cases h0 : t = W64 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hl : (u64Be t).length = 8 := u64Be_length t
    rw [List.take_of_length_le (by omega), beToU64_u64Be]

theorem rbLookup_eq_of_bootP {lim : w64} {Dn S : Data}
    (hrb : rbData (bootP lim) S = rbData (bootP lim) Dn)
    {n : GoString} (hn : n ∈ mvcc.restBuckets) : S.lookup n = Dn.lookup n := by
  have h1 : (rbData (bootP lim) S).lookup n = (rbData (bootP lim) Dn).lookup n := by rw [hrb]
  rw [rbData_lookup, rbData_lookup] at h1
  have hrbn : (bootP lim).RB n = true := by simp [bootP, hn]
  simpa [hrbn] using h1

theorem fkVals_fin_eq {Dn S : Data} (h : fkVals S = fkVals Dn) :
    dget S go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes =
      dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes := by
  have h1 := congrArg Prod.fst h
  simpa [fkVals, go_etcd_io.etcd.server.v3.storage.schema.metaName, mvcc.finKeyBytes] using h1

theorem fkVals_sched_eq {Dn S : Data} (h : fkVals S = fkVals Dn) :
    dget S go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes =
      dget Dn go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes := by
  have h1 := congrArg Prod.snd h
  simpa [fkVals, go_etcd_io.etcd.server.v3.storage.schema.metaName, mvcc.schedKeyBytes] using h1

theorem v3ConfStateIs_of_rb {lim : w64} {Dn S : Data}
    (hrb : rbData (bootP lim) S = rbData (bootP lim) Dn) {cs : ConfStateM} :
    v3ConfStateIs S cs ↔ v3ConfStateIs Dn cs := by
  have hm : go!"members" ∈ mvcc.restBuckets := by simp [mvcc.restBuckets]
  have hlu := rbLookup_eq_of_bootP hrb hm
  unfold v3ConfStateIs
  rw [hlu]

theorem authDataOf_of_rb {lim : w64} {Dn S : Data}
    (hrb : rbData (bootP lim) S = rbData (bootP lim) Dn) :
    authDataOf S = authDataOf Dn := by
  have hA := rbLookup_eq_of_bootP hrb (by simp [mvcc.restBuckets] : go!"auth" ∈ mvcc.restBuckets)
  have hU := rbLookup_eq_of_bootP hrb (by simp [mvcc.restBuckets] : go!"authUsers" ∈ mvcc.restBuckets)
  have hR := rbLookup_eq_of_bootP hrb (by simp [mvcc.restBuckets] : go!"authRoles" ∈ mvcc.restBuckets)
  unfold authDataOf
  rw [hA, hU, hR]

theorem bootWin_hard_transfer {lim : w64} {Dn S : Data} {m0 : MetaCI}
    (hmDn : metaIs Dn m0) (heq : hardEqData (bootP lim) Dn S m0) (hw : bootWin Dn) : bootWin S := by
  obtain ⟨hidx, hcl, hsc, hfn, hrb, hkey, hm00, -⟩ := hw
  have hiS : metaIdx S = metaIdx Dn := by rw [metaIdx_of_metaIs' heq.2.2.2.1, metaIdx_of_metaIs' hmDn]
  have h0m : m0 = (W64 0, W64 0) := by
    have h1 := metaIdx_of_metaIs' hmDn
    have h2 := metaIdx_of_metaIs' hm00
    have h3 := metaTermOf_of_metaIs hmDn
    have h4 := metaTermOf_of_metaIs hm00
    exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)
  refine ⟨hiS.trans hidx, heq.2.2.2.2.2.1.trans hcl, (fkVals_sched_eq heq.2.1).trans hsc,
    (fkVals_fin_eq heq.2.1).trans hfn, ?_, ?_, ?_, svKeyOk_of_bootP (heq.2.2.2.2.2.2 rfl)⟩
  · intro n hn
    rw [rbLookup_eq_of_bootP heq.2.2.1 hn]
    exact hrb n hn
  · have hnone : ∀ k, dget S mvcc.keyName k = none := by
      intro k
      rw [heq.1 k]
      rcases hkey with h | h <;> simp [dget, h]
    cases hs : S.lookup mvcc.keyName with
    | none => exact Or.inl rfl
    | some bk =>
      right; congr 1
      apply GMap.ext
      intro k
      have hk := hnone k
      simp [dget, hs] at hk
      simp [hk]
  · rw [← h0m]; exact heq.2.2.2.1

end pure

section cert
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Every `dbCert` guarantees well-formed `metaIs D (metaIdx D, metaTermOf D)` (so `UnsafeReadConsistentIndex`
cannot panic) and the bound on its stored storage version. -/
theorem metaIs_of_dbCert (γ : SrvRaft) (r : Option Nat) (D : Data) :
    dbCert (GF := GF) γ r D ⊢ ⌜metaIs D (metaIdx D, metaTermOf D) ∧ mvcc.svKeyOk D⌝ := by
  iintro H
  iunfold dbCert at H
  icases H with ⟨Himg, -, -⟩
  icases Himg with (Hsrv | %hwin)
  · iunfold srvImageOn at Hsrv
    icases Hsrv with ⟨⟨%γk, -, Hdb⟩, -⟩
    iunfold dbImageOn at Hdb
    icases Hdb with ⟨%A, %u, -, %hf, -⟩
    obtain ⟨-, hrest, -, hclm⟩ := hf
    obtain ⟨hci, ⟨t, ht⟩, -, -⟩ := hrest
    ipureintro
    have hte : metaTermOf D = t := metaTermOf_of_encMeta ht
    exact ⟨⟨hci, by rw [hte]; exact ht⟩, hclm.2⟩
  · ipureintro
    have hm := hwin.2.2.2.2.2.2.1
    rw [metaIdx_of_metaIs' hm, metaTermOf_of_metaIs hm]
    exact ⟨hm, hwin.2.2.2.2.2.2.2⟩

/-- Under `hardEqData (bootP lim) Dn S m0` and `∀ j, r = some j → j = 0`, `dbCertP` transfers directly
from `(r, Dn)` to `(none, S)` (and hence also to `(r, S)`). -/
theorem dbCertP_hard_transfer (γ : SrvRaft) (o : Prop) (r : Option Nat)
    (hr0 : ∀ j, r = some j → j = 0)
    (lim : w64) (Dn S : Data) (m0 : MetaCI)
    (hmDn : metaIs Dn m0) (heq : hardEqData (bootP lim) Dn S m0) :
    dbCertP (GF := GF) γ o r Dn ⊢ dbCertP γ o none S := by
  have hiS : metaIdx S = metaIdx Dn := by rw [metaIdx_of_metaIs' heq.2.2.2.1, metaIdx_of_metaIs' hmDn]
  have htS : metaTermOf S = metaTermOf Dn := by rw [metaTermOf_of_metaIs heq.2.2.2.1, metaTermOf_of_metaIs hmDn]
  iintro #H
  iunfold dbCertP at H
  icases H with ⟨#Himg, #Hconf, #Hrt⟩
  iunfold dbCertP
  isplitr
  · icases Himg with (Hsrv | %hwin)
    · ileft
      iunfold srvImageOn at Hsrv
      iunfold srvImageOn
      icases Hsrv with ⟨⟨%γk, %hpin, Hdb⟩, Hpair⟩
      isplitr
      · iexists γk
        isplitr; · ipureintro; exact hpin
        iunfold dbImageOn at Hdb
        iunfold dbImageOn
        icases Hdb with ⟨%A, %u, #Hl, %hf, #Hmv⟩
        obtain ⟨hi, hrest, hst, hcl⟩ := hf
        obtain ⟨hci, ⟨t, ht⟩, ⟨f, hf1, hrestB⟩, hauth⟩ := hrest
        iexists A, u
        iframe Hl
        isplitr
        · ipureintro
          refine ⟨by rw [hiS]; exact hi, ?_, hst, by rw [heq.2.2.2.2.2.1]; exact hcl.1,
            svKeyOk_of_bootP (heq.2.2.2.2.2.2 rfl)⟩
          refine ⟨?_, ⟨m0.2, heq.2.2.2.1.2⟩, ⟨f, hf1, ?_⟩, ?_⟩
          · rw [hiS, metaIdx_of_metaIs' hmDn]; exact heq.2.2.2.1.1
          · intro n hn hna
            rw [rbLookup_eq_of_bootP heq.2.2.1 hn]
            exact hrestB n hn hna
          · unfold authBucketsAt at hauth ⊢
            rw [authDataOf_of_rb heq.2.2.1]
            exact hauth
        · iapply (mvcc.api.mvccImage_congr (fun k => (heq.1 k).symm)
            (fkVals_fin_eq heq.2.1).symm (fkVals_sched_eq heq.2.1).symm) $$ Hmv
      · rw [hiS, htS]; iexact Hpair
    · iright
      ipureintro
      exact ⟨hwin.1, bootWin_hard_transfer hmDn heq hwin.2⟩
  isplitr
  · icases Hconf with ⟨%m, #Hca, #Hcw⟩
    iexists m
    rw [hiS]
    iframe Hca
    iunfold confRowW at Hcw
    iunfold confRowW
    icases Hcw with (%h1 | ⟨%m', #Hca', %h2⟩ | %h3)
    · ileft; ipureintro; intro cs hcs; exact h1 cs ((v3ConfStateIs_of_rb heq.2.2.1).1 hcs)
    · iright; ileft; iexists m'; iframe Hca'; ipureintro; intro cs hcs; exact h2 cs ((v3ConfStateIs_of_rb heq.2.2.1).1 hcs)
    · iright; iright; ipureintro; exact ⟨h3.1, fun cs hcs => h3.2 cs ((v3ConfStateIs_of_rb heq.2.2.1).1 hcs)⟩
  · iunfold dsRt at Hrt
    iunfold dsRt
    icases Hrt with (%h0 | ⟨%rt, %hrt, #Hrc⟩ | %hprov)
    · ileft; ipureintro; rw [hiS]; exact h0
    · iright; ileft; iexists rt; rw [hiS]; iframe Hrc; ipureintro
      rw [heq.2.2.2.2.1]; exact hrt
    · ileft; ipureintro
      have hj0 : uint.nat (metaIdx Dn) = 0 := hr0 _ hprov
      have h0 : metaIdx Dn = W64 0 := by word
      rw [hiS]; exact h0

open Classical in
/-- Stage-1 (`bootOpened γb`) commit preservation law for `kbStageB`: every `hardEqData`-preserving commit
keeps `kbStageB c γc γb r` intact. -/
theorem kbStageB_hard_step (c : DataNU) (γc γb : GName) (r : Option Nat)
    (hr0 : ∀ j, r = some j → j = 0)
    (lim : w64) (D0 : Data) (m0 : MetaCI) :
    ⊢ bootOpened (GF := GF) γb -∗
      □ (∀ (Dl Dn S : Data), ⌜hardEqData (bootP lim) D0 S m0 ∧ hardEqData (bootP lim) D0 Dn m0⌝ -∗
        kbStageB c γc γb r Dl Dn -∗ |==> kbStageB c γc γb r (if S = Dn then Dl else Dn) S) := by
  iintro #Hopen !> %Dl %Dn %S %hSDn HK
  obtain ⟨hS, hDn⟩ := hSDn
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, Hds, -, Hf⟩
  icases bootOpened_pos γb (1 : Qp).half n $$ [$Ha $Hopen] with ⟨Ha, %hnpos⟩
  have hDnS : hardEqData (bootP lim) Dn S m0 := hardEqData_of_same hDn hS
  have hiS : metaIdx S = metaIdx Dn := by
    rw [metaIdx_of_metaIs' hS.2.2.2.1, metaIdx_of_metaIs' hDn.2.2.2.1]
  iunfold dsKBP at Hds
  icases Hds with ⟨%C, #Hc, %hI, #Hdl, #Hdn, #Hne⟩
  ihave #HS0 : dbCertP c.γ (n < 3) none S $$ []
  · iapply dbCertP_hard_transfer c.γ (n < 3) r hr0 lim Dn S m0 hDn.2.2.2.1 hDnS $$ Hdn
  ihave #HSr : dbCertP c.γ (n < 3) r S $$ []
  · iunfold dbCertP at HS0
    iunfold dbCertP
    icases HS0 with ⟨H1, H2, H3⟩
    iframe H1 H2
    iapply dsRt_none c.γ.cl r S $$ H3
  have hImgS : Perennial.EtcdGrove.Skel.Model.Img skelP C (dataOf S) := by
    obtain ⟨h1, -, -⟩ := hI.2.1
    refine ⟨by simpa [dataOf, hiS] using h1, trivial, fun _ => Or.inl rfl⟩
  by_cases heq : S = Dn
  · subst heq
    simp only [↓reduceIte]
    imodintro
    iunfold kbStageB
    iexists n
    iframe Ha Hf
    isplitr
    · iunfold dsKBP
      iexists C; iframe Hc Hdl Hdn Hne
      ipureintro; exact hI
    · ipureintro; intro h0; omega
  · simp only [heq, ↓reduceIte]
    imod (mono_nat_own_update (GF := GF) (γ := γc) (uint.nat (metaIdx Dn)) hI.2.2) $$ Hf with ⟨Hf, -⟩
    imodintro
    iunfold kbStageB
    iexists n
    iframe Ha Hf
    isplitr
    · iunfold dsKBP
      iexists C; iframe Hc Hdn HSr
      isplitr
      · ipureintro; exact ⟨hI.2.1, hImgS, by rw [hiS]; exact Nat.le_refl _⟩
      · iintro -; iexact HS0
    · ipureintro; intro h0; omega

/-- (I-B; ledger "W02 hard-stop pre-image: a self-contained boot") **A pre-image holds no key at all**: `∅`, or the
meta bucket created empty. -/
theorem dget_of_preImageU {D : Data} (h : bkPreImageU D) (n k : GoString) : dget D n k = none := by
  rcases h with rfl | rfl
  · simp [dget]
  · unfold dget
    by_cases e : go_etcd_io.etcd.server.v3.storage.schema.metaName = n
    · subst e; rw [GMap.lookup_insert]; simp
    · rw [GMap.lookup_insert_ne _ _ e]; simp

/-- (I-B) **Two pre-images are `hardEqData`-equal at the meta pair `(0, 0)`**: neither holds a key, and `bootP`'s
tracked buckets (`mvcc.restBuckets`) do not include `meta`. -/
theorem hardEqData_preImageU (lim : w64) {Dn S : Data} (hDn : bkPreImageU Dn) (hS : bkPreImageU S) :
    hardEqData (bootP lim) Dn S (W64 0, W64 0) := by
  have hrb : ∀ D : Data, bkPreImageU D → ∀ n, (bootP lim).RB n = true → D.lookup n = none := by
    intro D hD n hn
    have hne : go_etcd_io.etcd.server.v3.storage.schema.metaName ≠ n := by
      intro e; subst e; simp [bootP] at hn; revert hn; decide
    rcases hD with rfl | rfl
    · simp
    · rw [GMap.lookup_insert_ne _ _ hne]; simp
  refine ⟨fun k => by rw [dget_of_preImageU hS, dget_of_preImageU hDn], ?_, ?_, ?_, ?_, ?_, fun _ n k v hv => ?_⟩
  · unfold fkVals; rw [dget_of_preImageU hS, dget_of_preImageU hS, dget_of_preImageU hDn, dget_of_preImageU hDn]
  · exact rbData_eq fun n hn => by rw [hrb S hS n hn, hrb Dn hDn n hn]
  · exact ⟨by rw [dget_of_preImageU hS]; rfl, by rw [dget_of_preImageU hS]; rfl⟩
  · unfold metaRaftTermOf; rw [dget_of_preImageU hS, dget_of_preImageU hDn]
  · rw [dget_of_preImageU hS, dget_of_preImageU hDn]
  · rw [dget_of_preImageU hS] at hv; cases hv

/-- (I-B) **A pre-image's meta pair is `(0, 0)`.** -/
theorem metaIs_of_preImageU {D : Data} (h : bkPreImageU D) : metaIs D (W64 0, W64 0) :=
  ⟨by rw [dget_of_preImageU h]; rfl, by rw [dget_of_preImageU h]; rfl⟩

/-- (I-B) **`dbCertP` transfers between pre-images** (`dbCertP_hard_transfer` at `hardEqData_preImageU`). -/
theorem dbCertP_pre_transfer (γ : SrvRaft) (o : Prop) (r : Option Nat) (hr0 : ∀ j, r = some j → j = 0)
    (lim : w64) {Dn S : Data} (hDn : bkPreImageU Dn) (hS : bkPreImageU S) :
    dbCertP (GF := GF) γ o r Dn ⊢ dbCertP γ o none S :=
  dbCertP_hard_transfer γ o r hr0 lim Dn S (W64 0, W64 0) (metaIs_of_preImageU hDn) (hardEqData_preImageU lim hDn hS)

open Classical in
/-- (I-B; ledger "W02 hard-stop pre-image: a self-contained boot") **The pre-image commit step for `kbStageB`, at
every boot count**: a commit that keeps the data a pre-image keeps `kbStageB c γc γb r`. At `n = 0` its
`preCreateB` facts are the commit's; at `n > 0` the certificate transfers (`dbCertP_pre_transfer`). -/
theorem kbStageB_pre_step (c : DataNU) (γc γb : GName) (r : Option Nat) (hr0 : ∀ j, r = some j → j = 0)
    (lim : w64) :
    ⊢ □ (∀ (Dl Dn S : Data), ⌜bkPreImageU S ∧ bkPreImageU Dn⌝ -∗
        kbStageB (GF := GF) c γc γb r Dl Dn -∗ |==> kbStageB c γc γb r (if S = Dn then Dl else Dn) S) := by
  iintro !> %Dl %Dn %S %hSDn HK
  obtain ⟨hS, hDn⟩ := hSDn
  have hpS : preCreateB S := ⟨bkPreImageU_metaIdx hS, hS⟩
  have hpDn : preCreateB Dn := ⟨bkPreImageU_metaIdx hDn, hDn⟩
  have hiS : metaIdx S = metaIdx Dn := by rw [bkPreImageU_metaIdx hS, bkPreImageU_metaIdx hDn]
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, Hds, %hpre, Hf⟩
  iunfold dsKBP at Hds
  icases Hds with ⟨%C, #Hc, %hI, #Hdl, #Hdn, #Hne⟩
  ihave #HS0 : dbCertP c.γ (n < 3) none S $$ []
  · iapply dbCertP_pre_transfer c.γ (n < 3) r hr0 lim hDn hS $$ Hdn
  ihave #HSr : dbCertP c.γ (n < 3) r S $$ []
  · iunfold dbCertP at HS0
    iunfold dbCertP
    icases HS0 with ⟨H1, H2, H3⟩
    iframe H1 H2
    iapply dsRt_none c.γ.cl r S $$ H3
  have hImgS : Perennial.EtcdGrove.Skel.Model.Img skelP C (dataOf S) := by
    obtain ⟨h1, -, -⟩ := hI.2.1
    refine ⟨by simpa [dataOf, hiS] using h1, trivial, fun _ => Or.inl rfl⟩
  by_cases heq : S = Dn
  · subst heq
    simp only [↓reduceIte]
    imodintro
    iunfold kbStageB
    iexists n
    iframe Ha Hf
    isplitr
    · iunfold dsKBP
      iexists C; iframe Hc Hdl Hdn Hne
      ipureintro; exact hI
    · ipureintro; exact hpre
  · simp only [heq, ↓reduceIte]
    imod (mono_nat_own_update (GF := GF) (γ := γc) (uint.nat (metaIdx Dn)) hI.2.2) $$ Hf with ⟨Hf, -⟩
    imodintro
    iunfold kbStageB
    iexists n
    iframe Ha Hf
    isplitr
    · iunfold dsKBP
      iexists C; iframe Hc Hdn HSr
      isplitr
      · ipureintro; exact ⟨hI.2.1, hImgS, by rw [hiS]; exact Nat.le_refl _⟩
      · iintro -; iexact HS0
    · ipureintro; intro _; exact ⟨hpDn, hpS⟩

end cert

section glue
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Borrow the database name for `walU.backendHard.spec` (plain `osAUncX`), splitting on `bkPreImageU D0`:
* Case 1 (`bkPreImageU D0`): stays at `hard = false` (`preCreateB D0`).
* Case 2 (`¬ bkPreImageU D0`): bumps `g.γb` from `n < 2` to `1` (`bootOpened g.γb`), sets `hard = true`,
  and returns `odb = some D0` with `dbCert c.γ r D0` (hence `metaIs D0 (metaIdx D0, metaTermOf D0)`). -/
private theorem bornEntryHard
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (R : Roots) (q : Qp)
    (p : Option Nat) (odb : Option backend.Data) (Q : DA → Unit → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let au := osAUncX (L := atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
      (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB;
    ⊢ notCrashed (GF := GF) -∗ dataStoreB c img eqD L g γd γf WLb -∗
      ghostVar g.γv (1 : Qp).half (BornPh.rest none none) -∗ ghostVar g.γpv (1 : Qp).half (p, odb) -∗
      Robust.dataPin g.γR R -∗ osCallPerm (L := atCtxD L) (callKey R c.dd) q -∗ au ={⊤}=∗
      notCrashed ∗ ghostVar g.γpv (1 : Qp).half (p, odb) ∗ au ∗
      ∃ (js : Ino) (hs : NamesH) (D : Data),
        ⌜(hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i)) ∧
          (hs.cur !! go!"db" = none ↔ odb = none) ∧ (odb = some D ∨ (odb = none ∧ D = ∅))⌝ ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard js ∗
        osNames (L := atCtxD L) js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
        osCallPerm (L := atCtxD L) (callKey R (config.snapDirOf c.dd)) q ∗
        ((⌜preCreateB D⌝ ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none)) ∨
         (⌜odb = some D ∧ ¬ bkPreImageU D⌝ ∗ dbCert c.γ p D ∗ bootOpened g.γb ∗
          ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none none none true))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  letI : GooseLocalGS GF := atCtxD L
  iintro Hnc #Hs Hv Hpc #HpR Hq Hau
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  icases restCB_lend c eqD (n < 3) n (rmLiveB γf WLb) L g.γR g.γM d R q $$ [Hc HpR Hq]
    with ⟨%js, %hs, ⟨%hen, %hck, %hname⟩, #HpJ, Hc1, Hq, Hc⟩
  · iframe Hc HpR Hq
  ihave Hq := osCallPerm_congr q hck.symm $$ Hq
  by_cases hpre : bkPreImageU (d.db.getD ∅)
  · imod ghostVar_update_halves (BornPh.rest (some (js, hs, hs)) none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc HK Hst] with -
    · inext; ileft
      iunfold dataRepB
      iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
      iexists n; iframe Hn Hpf
      iexists (BornPh.rest (some (js, hs, hs)) none); iframe Hv'
      isplitl [Htr]; · simp only [bornTakeRowB, BornPh.mode, BornPh.inst]; iexact Htr
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
      iframe Hc HK Hst
      iexists w0; iframe HB0; ipureintro; exact hn
    imodintro
    iframe Hnc Hpc Hau
    iexists js, hs, d.db.getD ∅
    iframe HpJ Hc1 Hq
    isplitr
    · ipureintro; exact ⟨hen, hname, by cases d.db <;> simp⟩
    · ileft; iframe Hv; ipureintro; exact ⟨bkPreImageU_metaIdx hpre, hpre⟩
  · have hdb : ∃ D0, d.db = some D0 := by
      cases he : d.db with
      | none => exfalso; rw [he] at hpre; exact hpre (Or.inl rfl)
      | some D0 => exact ⟨D0, rfl⟩
    obtain ⟨D0, hdb⟩ := hdb
    have hD0 : d.db.getD ∅ = D0 := by rw [hdb]; rfl
    rw [hD0] at hpre
    -- Extract persistent `dbCert c.γ d.prov D0` from `HK` (`orow (some D0)`).
    isimp only [hdb, orow_some] at HK
    iunfold dsKBFZ at HK
    icases HK with ⟨Hds, Hfl⟩
    iunfold dsKB at Hds
    icases Hds with ⟨%C, #Hcl, %hI, #Hdb0, #Hdb1, #Hdbn⟩
    -- Ensure `n ≥ 1` (if `n = 0`, bump `0 → 1`; if `n = m + 1`, keep `n`), minting `bootOpened g.γb`.
    cases n with
    | zero =>
      have hsp := ((monoNatAuthOwn_fractional (GF := GF) g.γb 0).fractional (1 : Qp).half (1 : Qp).half)
      rw [Qp.half_add_half] at hsp
      ihave Hball : monoNatAuthOwn (GF := GF) g.γb 1 0 $$ [Hn Hst]
      · iapply hsp.2; iframe Hn Hst
      imod (mono_nat_own_update (GF := GF) (γ := g.γb) 1 (by omega)) $$ Hball with ⟨Hball, #Hlb1⟩
      icases monoNatAuthOwn_halves (GF := GF) g.γb 1 $$ [Hball] with ⟨Hn, Hst⟩
      · iexact Hball
      have hbw : ∀ s u, bornWin (some (js, hs, hs)) 0 s u → bornWin (some (js, hs, hs)) 1 s u := by
        intro s u ⟨hm, _⟩
        refine ⟨hm, fun _ => Or.inr ?_⟩
        cases u with
        | none => simp at hm
        | some hw =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩; rfl
      imod ghostVar_update_halves (BornPh.rest (some (js, hs, hs)) none none none true) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
      imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hv' Htr Hc Hfl Hst] with -
      · inext; ileft
        iunfold dataRepB
        iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
        iexists 1; iframe Hn
        isplitr
        · iunfold preFinB; iright; ipureintro; omega
        iexists (BornPh.rest (some (js, hs, hs)) none none none true); iframe Hv'
        isplitl [Htr]; · simp only [bornTakeRowB, BornPh.mode, BornPh.inst]; iexact Htr
        isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
        isplitl [Hc]
        · iunfold restCB at Hc
          iunfold restCB
          icases Hc with ⟨%hpr, %R0, %jd, %hd, %om, %os, %M, %E, %hf0, #HpR0, #HpM0, Hl0, Hl1, Hbody, Hroot⟩
          isplitr; · ipureintro; exact hpr
          iexists R0, jd, hd, om, os, M, E
          isplitr; · ipureintro; exact hf0
          iframe HpR0 HpM0 Hl0 Hl1 Hroot
          cases os with
          | none =>
            isimp only [orow_none] at Hbody
            isimp only [orow_none]
            icases Hbody with ⟨%hME, Hga, -⟩
            iframe Hga
            ipureintro; exact ⟨hME.1, hME.2.1, fun s => hbw s none (hME.2.2 s)⟩
          | some jh =>
            isimp only [orow_some] at Hbody
            isimp only [orow_some]
            icases Hbody with ⟨%u, %nl, %hW0, Hcl0, Hsp0, Hsc0, Hrm0, Hdbr0, Hraw0⟩
            iexists u, nl
            isplitr; · ipureintro; exact ⟨hbw jh u hW0.1, hW0.2⟩
            iframe Hcl0 Hsp0 Hsc0 Hrm0 Hraw0
            iunfold dbRowP at Hdbr0; iunfold dbRowP
            cases d.db with
            | none =>
              isimp only [orow_none] at Hdbr0
              isimp only [orow_none]
              iexact Hdbr0
            | some D' =>
              isimp only [orow_some] at Hdbr0
              isimp only [orow_some]
              icases Hdbr0 with ⟨%i, H1, H2, H3⟩
              iexists i
              iframe H1 H2
              iapply dbCertP_mono c.γ (fun _ => by omega) d.prov D' $$ H3
        isplitl [Hfl]
        · isimp only [hdb, orow_some]
          iunfold dsKBFZ
          isplitr [Hfl]
          · iunfold dsKB; iexists C; iframe Hcl Hdb0 Hdbn; ipureintro; exact hI
          · iunfold bornFloorZ at Hfl; iunfold bornFloorZ
            icases Hfl with ⟨%f, Hf, %hb⟩
            iexists f; iframe Hf; ipureintro; exact ⟨hb.1, hb.2.1, fun h => by omega⟩
        iframe Hst
        iexists w0; iframe HB0
        ipureintro
        refine ⟨fun _ => Or.inr ⟨by trivial, by trivial, ⟨D0, hdb, hpre⟩⟩,
          (fun h => by rw [hdb] at h; cases h), fun _ => ⟨D0, hdb, hpre⟩, hn.2.2.2⟩
      imodintro
      iframe Hnc Hpc Hau
      iexists js, hs, D0
      iframe HpJ Hc1 Hq
      isplitr
      · ipureintro; exact ⟨hen, hname, Or.inl hdb⟩
      · iright
        iframe Hdb0 Hv
        isplitr; · ipureintro; exact ⟨hdb, hpre⟩
        iunfold bootOpened; iexact Hlb1
    | succ m =>
      ihave #HlbN := monoNatLbOwn_get g.γb (1 : Qp).half (m + 1) $$ Hn
      ihave #Hlb1 := monoNatLbOwn_le 1 (by omega : 1 ≤ m + 1) $$ HlbN
      imod ghostVar_update_halves (BornPh.rest (some (js, hs, hs)) none none none true) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
      imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc Hfl Hst] with -
      · inext; ileft
        iunfold dataRepB
        iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
        iexists (m + 1); iframe Hn Hpf
        iexists (BornPh.rest (some (js, hs, hs)) none none none true); iframe Hv'
        isplitl [Htr]; · simp only [bornTakeRowB, BornPh.mode, BornPh.inst]; iexact Htr
        isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
        iframe Hc Hst
        isplitl [Hfl]
        · isimp only [hdb, orow_some]
          iunfold dsKBFZ
          isplitr [Hfl]
          · iunfold dsKB; iexists C; iframe Hcl Hdb0 Hdbn; ipureintro; exact hI
          · iexact Hfl
        iexists w0; iframe HB0
        ipureintro
        refine ⟨fun hnr => ?_, (fun h => by rw [hdb] at h; cases h), fun _ => ⟨D0, hdb, hpre⟩, hn.2.2.2⟩
        rcases hn.1 hnr with h0 | ⟨hm1, -, -⟩
        · omega
        · exact Or.inr ⟨hm1, by trivial, ⟨D0, hdb, hpre⟩⟩
      imodintro
      iframe Hnc Hpc Hau
      iexists js, hs, D0
      iframe HpJ Hc1 Hq
      isplitr
      · ipureintro; exact ⟨hen, hname, Or.inl hdb⟩
      · iright
        iframe Hdb0 Hv
        isplitr; · ipureintro; exact ⟨hdb, hpre⟩
        iunfold bootOpened; iexact Hlb1

/-- Atomic open glue for `walU.backendHard.spec` (plain `osAUncX`), uniform over both cases:
* `hard = false` (`preCreateB D`)
* `hard = true` (`bootOpened g.γb` and `odb = some D`). -/
private theorem bornOpenGlueHard
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB)
    (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (js : Ino) (hs : NamesH) (p : Option Nat) (odb : Option backend.Data) (D : backend.Data)
    (γo γc : GName) (Out : backend.Data → IProp GF) (gic gout : GName)
    (hard : Bool) (Q : DA → Unit → IProp GF)
    (hD : odb = some D ∨ (odb = none ∧ D = ∅)) :
    letI : GooseLocalGS GF := atCtxD L;
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    let au := osAUncX (L := atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
      (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB;
    dataStoreB c img eqD L g γd γf WLb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none none none hard) ∗
    ghostVar g.γpv (1 : Qp).half (p, odb) ∗
    tokQ γo ∗ £ 4 ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗
    □ (⌜odb = none⌝ → dsKB c.γ p D D) ∗
    (if hard then iprop(⌜odb = some D⌝ ∗ bootOpened g.γb) else iprop(⌜preCreateB D⌝)) ∗
    au ⊢
    dataOpenUpdC (dataBkPath cfg) js hs D (kbStageB c γc g.γb p) (kbStageIC c g.γb) Out gic gout γo (gqOf γo)
      (fun _ => iprop(True)) (fun _ => iprop(True)) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  let au := osAUncX (L := atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
    (fun d _ => dataAbsU (GF := GF) γd (1 : Qp).half (openStep d)) Q dataMB
  let path := dataBkPath cfg
  let pre := iprop(dataStoreB c img eqD L g γd γf WLb ∗
    ghostVar g.γv (1 : Qp).half (BornPh.rest (some (js, hs, hs)) none none none hard) ∗
    ghostVar g.γpv (1 : Qp).half (p, odb) ∗
    tokQ γo ∗ £ 4 ∗ monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗
    □ (⌜odb = none⌝ → dsKB c.γ p D D) ∗
    (if hard then iprop(⌜odb = some D⌝ ∗ bootOpened g.γb) else iprop(⌜preCreateB D⌝)) ∗
    au)
  change pre ⊢ _
  iintro Hin
  ihave %hfs : ⌜∃ cx, theFs GF = some cx⌝ $$ [Hin]
  · iunfold pre at Hin
    icases Hin with ⟨#Hs, -⟩
    iunfold dataStoreB at Hs
    icases Hs with ⟨-, %hp, -⟩
    ipureintro; exact hp.2.1
  obtain ⟨cf, hfs⟩ := hfs
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h := cf.ne; rw [hS] at h; exact h
  simp only [dataOpenUpdC, onFs_eq]
  iintro %P %W %Pk -
  iapply Fs.osAUnc_coiter _ _ _ pre _ $$ [] Hin
  iintro !> Hin
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold pre at Hin
  icases Hin with ⟨#Hs, Hv, Hpc, Htok, Hlc, Hcap, #Htie, #HstG, Hau⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨#Hinv, -, #Hhand, -⟩
  imod inv_acc (dataBN_sub_openMaskB path) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  icases ghostVar_agree g.γpv _ _ _ _ $$ Hpc Hpv with %hpv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpv
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, HK, Hst, %w0, #HB0, %hn⟩
  have hz : d.db = none → n = 0 := fun h => (hn.2.1 h).1
  have hn1 : n = 1 → ¬ bkPreImageU D := by
    intro h1
    obtain ⟨D', hdb', hnb'⟩ := hn.2.2.1 h1
    rcases hD with h | ⟨h, -⟩
    · rw [h] at hdb'; cases hdb'; exact hnb'
    · rw [h] at hdb'; cases hdb'
  -- (I-S; codex-1 #92 7682113143, WAL lead 88) past the boot the rest's boot WAL has a synced record: the floor's witness
  ihave #Hnz3 : □ (⌜3 ≤ n⌝ → floorNz γf) $$ []
  · iintro !> %h3
    iapply floorNz_boot γf w0 (hn.2.2.2 (fun hnr => by rcases hn.1 hnr with h | ⟨h, -⟩ <;> omega)) $$ HB0
  icases bornOpen_restFloor c L γf γc d D n hD hz $$ HK Htie Hnz3 with ⟨Hds, Hfl⟩
  -- Open `au` (`osAUncX`) inside `dataMB ⊆ openMaskB path`.
  imod (fupd_mask_subseteq (dataMB_sub_openB path)) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ dataMB $$ Hau
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hd with %hx
  subst x
  ihave ⟨Hn, %hpreN⟩ : iprop(monoNatAuthOwn g.γb (1 : Qp).half n ∗ ⌜n = 0 → preCreateB D⌝) $$ [Hn]
  · cases hard
    · isimp only [Bool.false_eq_true, ↓reduceIte] at HstG
      icases HstG with %hp
      iframe Hn; ipureintro; exact fun _ => hp
    · isimp only [↓reduceIte] at HstG
      icases HstG with ⟨-, #Hbo⟩
      icases bootOpened_pos g.γb (1 : Qp).half n $$ [$Hn $Hbo] with ⟨Hn, %hpos⟩
      iframe Hn; ipureintro; intro h0; omega
  have hn0 : n = 0 → metaIdx D = W64 0 := fun h0 => (hpreN h0).1
  icases bornOpen_spine c eqD L g γf WLb d n js hs D γo γc hD hz hn0 hn1 $$ Hc Hds with
    ⟨Hdbn, Hfile, #Hcert, Hds, Hsp⟩
  iunfold dsKB at Hds
  icases Hds with ⟨%C, #HclC, %hIC, #HdbC1, #HdbC2, #HdbCn⟩
  ihave ⟨Hcap, #Hlb⟩ : iprop(monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) ∗ monoNatLbOwn γc (uint.nat (metaIdx D))) $$ [Hcap]
  · ihave #Hlb := monoNatLbOwn_get γc 1 (uint.nat (metaIdx D)) $$ Hcap
    iframe Hcap Hlb
  ihave HK : kbStageB c γc g.γb d.prov D D $$ [Hst Hcap]
  · iunfold kbStageB
    iexists n
    iframe Hst Hcap
    isplitr
    · iunfold dsKBP
      iexists C; iframe HclC Hcert
      isplitr; · ipureintro; exact hIC
      iintro %hne; exact absurd rfl hne
    · ipureintro; intro h0; exact ⟨hpreN h0, hpreN h0⟩
  imodintro
  isplitl [Hdbn Hfile HK]
  · isplitl [Hdbn]; · iExactEq Hdbn; rfl
    isplitl [Hfile]; · iExactEq Hfile; rfl
    iExactEq HK; rfl
  iframe Hnc
  isplit
  · iintro ⟨Hdbn, Hfile, HK⟩
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ [Hα] with Hau
    · iexact Hα
    imod Hmc with -
    icases Hsp with ⟨Hback, -⟩
    ihave Hc := Hback $$ [Hdbn] [Hfile]
    · iExactEq Hdbn; rfl
    · iExactEq Hfile; rfl
    icases Hfl with ⟨Hback, -⟩
    ihave Hf := Hback $$ []
    · iunfold dsKB; iexists C; iframe HclC HdbC1 HdbCn; ipureintro; exact hIC
    icases bornOpen_abort c g.γb γc d.prov D n $$ Hn HK with ⟨Hn, Hst, Hcap⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hc Hf Hst] with -
    · inext; ileft
      iunfold dataRepB
      iexists d; iframe Hd Hl1 Hl2 Hpv Hrow
      iexists n; iframe Hn Hpf
      iexists (BornPh.rest (some (js, hs, hs)) none none none hard)
      iframe Hv' Htr
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
      iframe Hc Hf Hst
      iexists w0; iframe HB0; ipureintro; exact hn
    imodintro
    try simp only
    iunfold pre
    iframe Hs Hv Hpc Htok Hlc Hcap Htie HstG Hau
  · iintro %y ⟨%hcr, #Hrec, Hout⟩
    have e : openStep d = {d with db := some D} := by
      rcases hD with h | ⟨h, rfl⟩
      · rw [openStep, h]; simp only [← h]
      · simp only [openStep, h]
    iunfold dataAbsU at Hα Hd
    imod ghostVar_update_halves (openStep d) γd _ _ $$ Hα Hd with ⟨Hα, Hd⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %() [Hα] with -
    · iunfold dataAbsU; iexact Hα
    imod Hmc with -
    icases Hfl with ⟨-, Hcommit⟩
    imod Hcommit $$ Hlb with ⟨Hfr, #Hfl, #Hfz⟩
    icases (lc_split (n := 1) (m := 3)).1 $$ Hlc with ⟨Hlc, Hrest⟩
    icases (lc_split (n := 1) (m := 2)).1 $$ Hrest with ⟨H1, Hrest⟩
    icases (lc_split (n := 1) (m := 1)).1 $$ Hrest with ⟨H2, H3⟩
    imod bornOpen_record c img L g γf WLb y.2 d.prov D γo γc Out gic gout path P W Pk
      $$ Hhand Hlc Hrec with #Hpo
    icases Hsp with ⟨-, Hcommit⟩
    ihave Hb := Hcommit $$ %y.1 %y.2 %hcr Hout Hpo Htok H1 H2 H3 Hfl Hfz Hfr
    imod ghostVar_update_halves (BornPh.ropen js γo γc d.db) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
    imod ghostVar_update_halves (d.prov, some D) g.γpv _ _ $$ Hpc Hpv with ⟨Hpc, Hpv⟩
    imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hb] with -
    · inext; ileft
      iunfold dataRepB
      iexists {d with db := some D}
      isplitl [Hd]; · isimp only [e] at Hd; iunfold dataAbsU; iexact Hd
      isplitl [Hl1]; · iexact Hl1
      isplitl [Hl2]; · iexact Hl2
      isplitl [Hpv]; · iexact Hpv
      isplitl [Hrow]; · iExactEq Hrow; rfl
      iexists n; iframe Hn Hpf
      iexists (BornPh.ropen js γo γc d.db)
      isimp only [bornModeB, BornPh.mode]
      iframe Hv' Hb
      iExactEq Htr; rfl
    imodintro; itrivial

private theorem empty_db_conf_bh (cl : Cluster) (cs : ConfStateM) (h : v3ConfStateIs ∅ cs) :
    confStateIs cs (bootPfx cl 0) := by
  obtain ⟨ms, hm, -, hv, hl, ho, hn, ha⟩ := h
  have he : ms = [] := by
    cases ms with
    | nil => rfl
    | cons m ms =>
      have h := (hm _ _).mpr ⟨m, List.mem_cons_self, rfl, rfl⟩
      simp at h
  subst he
  simp only [List.filter_nil, List.map_nil] at hv hl
  unfold confStateIs bootPfx Membership.simple
  have hE : ([] : List w64) ≡ₚ GMap.elements (∅ : GSet w64) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_nil (GMap.NoDup_elements _)).2 ?_
    intro k
    rw [GMap.elem_of_elements]
    simp only [List.not_mem_nil, false_iff]
    exact GMap.not_elem_of_empty k
  simp only [List.take_zero, GMap.listToSet]
  exact ⟨hv.trans hE, by rw [ho]; exact hE, hl.trans hE, by rw [hn]; exact hE, ha⟩

private theorem empty_dsKB_bh (γ : ServerRaftNames) (r : Option Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ srvRaftLogInv (GF := GF) γ ={⊤}=∗ □ dsKB γ.raft r ∅ ∅ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hlog
  ihave %hb := srvRaftLogInv_bootLen_pos γ $$ Hlog
  ihave #Hcl : isCommittedLogLb (GF := GF) γ.raft.cl [] $$ []
  · iapply isCommittedLogLb_nil (GF := GF) γ.raft.cl
  imod srv_confAt_simple (GF := GF) γ [] 0 (by simp) ⊤ CoPset.subseteq_top CoPset.subseteq_top $$ [Hlog Hcl] with #Hconf
  · iframe Hlog Hcl
  imodintro
  iintro !>
  ihave #Hdb : dbCert (GF := GF) γ.raft r ∅ $$ []
  · iunfold dbCert
    isplitr
    · iright; ipureintro; exact (preCreateB_window ⟨bootStageB_empty, Or.inl rfl⟩).1
    isplitr
    · iexists Membership.simple γ.raft.cfg
      rw [metaIdx_empty]
      isplitr; · iExactEq Hconf; rfl
      iunfold confRowW
      iright; iright; ipureintro; exact ⟨hb, empty_db_conf_bh γ.raft.cl⟩
    iunfold dsRt
    ileft; ipureintro; exact metaIdx_empty
  iunfold dsKB
  iexists []
  isplitr; · iExactEq Hcl; rfl
  iframe Hdb
  isplitr
  · ipureintro
    have hi := Perennial.EtcdGrove.Skel.Model.bootStage_img [] bootStage_dataOf_empty
    exact ⟨hi, hi, Nat.le_refl _⟩
  iintro %h; exact absurd rfl h

private theorem syncCap_bh (c : DataNU) (γf γb : GName) (r : Option Nat) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ backend.kbSyncI (GF := GF) (kbStageB c γf γb r) (fun D => monoNatLbOwn γf (uint.nat (metaIdx D))) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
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
    iexists n; iframe Ha
    isplitr [Hf]
    · iunfold dsKBP
      iexists C; iframe Hc
      isplitr; · ipureintro; exact ⟨hI.2.1, hI.2.1, Nat.le_refl _⟩
      isplitl; iexact Hn; isplitl; iexact Hn
      iintro %h; exact absurd rfl h
    · isplitr; · ipureintro; exact fun h => ⟨(hpre h).2, (hpre h).2⟩
      iexact Hf
  · iintro !>; iexact Hlb

private theorem bootOpenLawR_of_zero {cl : Cluster} {P : BParams} {md : BModeF HasLC.hasLC GF}
    {D : Data} {Lk : TLink GF} {Ir : BNames → IProp GF} {Q : BNames → w64 → IProp GF}
    {Pr : ApplyNames → GMap GoString BktData → IProp GF}
    {HkOk : (BNames → Data → IProp GF) → Prop} (h0 : metaIdx D = W64 0) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    bootOpenLaw (GF := GF) cl P md D Lk Ir Q Pr HkOk ⊢
      bootOpenLawR cl P md D Lk Ir Q Pr HkOk := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hl
  iunfold bootOpenLawR
  iintro !> %γA %π0 %gx %bh %ci %lgh %hm #Hp1 #Hp2 #Hp3 #Hp4 #Hbh #Hci #Htp #Hinv #Hhk
  have hm0 : π0.m0.1 = W64 0 := (metaIdx_of_metaIs' hm).symm.trans h0
  iunfold bootOpenLaw at Hl
  imod Hl $$ %γA %π0 %gx %bh %ci %lgh %hm Hp1 Hp2 Hp3 Hp4 Hbh Hci Htp Hinv Hhk
    with ⟨%Hk, %hok, #Hhk2, #Hic, #Hpr⟩
  imodintro
  iexists Hk
  isplitr; · ipureintro; exact hok
  iframe Hhk2 Hic
  iintro !> %γB Hls
  iapply Hpr $$ %γB [Hls]
  iExactEq Hls
  rw [hm0]; rfl

private theorem bornExistHalf_true
    (hEx : bootstrapBackend.existHalfIff.law (GF := GF) (hG := ⟨G, atCtxD L⟩))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (js : Ino) (hs : NamesH) (D0 : backend.Data)
    (hname : hs.cur !! go!"db" = none ↔ (some D0 : Option backend.Data) = none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b;
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗ ⌜b = true⌝ }} := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ Hp HΦ
  wp_apply (hEx (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs) $$ [Hp] as %b ⟨Hf, %hb⟩
  · iexact Hp
  iapply HΦ
  iframe Hf
  ipureintro
  have h := (hb (config.snapDirOf cfg.DataDir') go!"db" rfl (by unfold NameOk; decide)).trans hname
  cases b
  · exact absurd (h.mp rfl) (by simp)
  · rfl

/-- I-F, I-B. `bornExistHalf` with no `Exist` evidence (`bootstrapBackend.specVse`'s `XE := fun _ => True`, W06
C1.1): Case 1's scan does not depend on the `Exist` result. -/
private theorem bornExistHalfT
    (hEx : bootstrapBackend.existHalfIff.law (GF := GF) (hG := ⟨G, atCtxD L⟩))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (js : Ino) (hs : NamesH)
    (odb : Option backend.Data) (D0 : backend.Data)
    (hname : hs.cur !! go!"db" = none ↔ odb = none)
    (hdata : odb = some D0 ∨ (odb = none ∧ D0 = ∅)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs ∗
      ⌜(b = false → D0 = ∅) ∧ (b = true → odb ≠ none)⌝ ∗ (fun _ => iprop(True)) b }} := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ Hp HΦ
  wp_apply (bornExistHalf hEx cfg js hs odb D0 hname hdata) $$ [Hp] as %b ⟨Hf, %hb⟩
  · iexact Hp
  iapply HΦ
  iframe Hf
  isplitr
  · ipureintro; exact hb
  · itrivial

private theorem syncLaw_triv (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataNU)
    (γc γb : GName) (r : Option Nat) (gic gout γo : GName) (hfs : ∃ cf, theFs GF = some cf) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ bootSyncLaw (openSeedMd c γc γb r (kbStageIC c γb) (fun D => monoNatLbOwn γc (uint.nat (metaIdx D))) gic gout γo)
      (fun _ => iprop(True)) (fun _ => iprop(True)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  obtain ⟨⟨S, ok, has, ne⟩, hcf⟩ := hfs
  simp only [bootSyncLaw, openSeedMd, hcf]
  letI := S; letI := ok; letI := has
  iintro %y -
  imod (osLogLb_0 (L := atCtxD L)) with #Hlb0
  imodintro
  iexists 0
  iframe Hlb0
  iintro -; itrivial

end glue

section bh
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Discharge W02 `walU.backendHard.spec` at `WalU.FW ℓ L` and `FDB c img eqD p L`**:
* Case 1 (`bkPreImageU D0`): `hCase1` (`bootstrapBackend.wp_proofVse`) + `openCertB_bootOpenLawL`.
* Case 2 (`¬ bkPreImageU D0`): `hCase2` (`bootstrapBackend.wp_proofHard`) + `kbStageB_hard_step`.
Both arms use `WalU.walHardU_vse` on `WalU.walHardU ℓ γw` and return `WalU.walHardBU ℓ γw bkl` on success. -/
theorem walU_backendHard_FDB
    (ℓ : WalU.WalLoc) (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hdir : cfg.DedicatedWALDir' = ℓ.dir) (hcl : p.cl = c.cl)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit)
    (hVseW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) (hG := ⟨G, atCtxD L⟩) walSrvMr)
    (hTorn : WalU.walHardU_vse_torn.law (GF := GF) (hG := ⟨G, atCtxD L⟩) ℓ)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hCase1 : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ (WPre WPost : IProp GF),
        ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
          {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
        bootstrapBackend.specVse cfg WPre WPost iprop(False) (fun pr => iprop(⌜pr = (W64 0, W64 0)⌝)) (fun _ => iprop(True))
          (fun _ => iprop(True)) true)
    (hCase2 : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ (WPre WPost : IProp GF),
        ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
          {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
        bootstrapBackend.specHard cfg WPre WPost)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    walU.backendHard.spec (WalU.FW ℓ L) (FDB c img eqD p L WLb) cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtxD L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS GF := atCtxD L1
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L1⟩
  intro hT hR γw γd ss Q Lk γr k0 Ir
  simp only [WalU.FW, FDB]
  iintro %Φ ⟨#Hpkg, #Hz, %hcfgAll, Hfg, #Hvoff, #Htp, Hlc, Hwal, Hst, Hsn, #Hcert, Hau, #Hl, HLB, HIr⟩ HΦ
  obtain ⟨hcfg, hlen, hwd, hdbo, -⟩ := hcfgAll
  have hdne : cfg.DedicatedWALDir' ≠ [] := by rw [hwd]; simp [srvWalDirOf]
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv, %pv, %hr0, Hpc⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', -⟩, -, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, -⟩
  icases (osCallPerm_halves (callKey R c.dd) q).1 $$ Hq with ⟨Hq, -⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨-, %hfs, %hfit⟩, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R $$ HpR' HpR
  subst R'
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  iunfold openLinkB at Hl
  icases Hl with ⟨%hf, #Hlog, #Hlb, #Hlk⟩
  -- (I-L; D67 lead 17, as `dataU.bootstrapBackend_holdsB`) The open's names: the caller's, with the member's storage
  -- registry. Neither `srvPr`, `srvRaftLogInv`, `srvRLogLb` nor `bootLinkCert` reads `reg`.
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hf' : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 := hf
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hlog' := eHlog $$ Hlog
  have eHlb : srvRLogLb (GF := GF) γr.raft [] ⊢ srvRLogLb (GF := GF) γr'.raft [] := BIBase.Entails.rfl
  ihave #Hlb' := eHlb $$ Hlb
  have eHlk : bootLinkCert (GF := GF) Lk γr k0 ⊢ bootLinkCert (GF := GF) Lk γr' k0 := BIBase.Entails.rfl
  ihave #Hlk' := eHlk $$ Hlk
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornEntryHard c img eqD (atCtxD L1) g γd γf (WLb γf) R q.half r odb Q
    $$ Hnc Hs Hv Hpc HpR Hq Hau
    with ⟨Hnc, Hpc, Hau, %js, %hs, %D0, ⟨%hfile, %hname, %hdata⟩, #HpS, Hdbc, Hcp, Hcase⟩
  imod empty_dsKB_bh (L := L1) γr'.raft r $$ Hlog' with #Hempty
  imod tokQ_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out : Data → IProp GF := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R js q.half hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  let md := openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo
  ihave #HstK := kbStageB_stepI (GF := GF) c γc g.γb r
  ihave #HsyK := syncCap_bh (L := L1) c γc g.γb r
  have hVseU := WalU.walHardU_vse (GF := GF) (hG := hG) hVseW ℓ hTorn cfg.Logger' cfg.DedicatedWALDir' hdir γw
  icases Hcase with (⟨%hpre, Hv⟩ | ⟨⟨%hdb, %hnb⟩, #HdbD0, #Hlb1, Hv⟩)
  · -- **Case 1 (`bkPreImageU D0`, `n = 0`)**: reuse `bootstrapBackend.wp_proofVse` + `openCertB_bootOpenLawL`.
    ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
        £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (fun _ => iprop(True)) (fun _ => iprop(True)) P W Pk md)
        $$ [Hv Hpc Ho Hlc Hcap Hau]
    · iintro Hpre Hlc1
      ihave Hupd := bornOpenGlueHard cfg c img eqD (atCtxD L1) g γd γf (WLb γf) js hs r odb D0 γo γc Out
        gic gout false Q hdata $$ [Hv Hpc Ho Hlc Hlc1 Hcap Hau]
      · iframe Hs Hv Hpc Ho Hcap Hau
        isplitl [Hlc Hlc1]
        · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
        isplitr
        · iintro !> %hn
          have he : D0 = ∅ := by
            rcases hdata with h | ⟨-, h⟩
            · rw [hn] at h; cases h
            · exact h
          rw [he, ← hf'.1]; iexact Hempty
        · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; exact hpre
      ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
      · isplitl [Hpre]; · iexact Hpre
        imodintro; itrivial
      dsimp only [md, openSeedMd]
      iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
        (kbStageIC c g.γb) Out gic gout γo (gqOf γo) (config.snapDirOf cfg.DataDir') hnf rfl
        (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True))
        (fun _ => by iintro -; itrivial) (fun _ => by iintro -; itrivial) (fun _ => iprop(True))
      iframe Hn0 HstK HsyK Hgic Hgout Hupd
    have hp0 := bootKB_P Classical.ofNonempty null γd (storage.openLimit cfg) hcfg.2.1 hcfg.2.2.1
    obtain ⟨_, hci, hh, hwf, hlim, _⟩ := hp0
    let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
    ihave #Hlaw0 := openCertB_bootOpenLawL c (atCtxD L1) γd γf γc g r (kbStageIC c g.γb) Out gic gout γo cfg
      (bootP (storage.openLimit cfg)) γr' k0 Lk Ir BQ D0 ⟨hci, hh, hwf, hlim, hpre.2, hf'⟩ hg
      $$ Hcert Hpin Hlog' Hlb' [] Hlk'
    · iintro !> %γB %a %b %hab -; imodintro; itrivial
    ihave #HlawR := bootOpenLawR_of_zero (L := L1) hpre.1 $$ Hlaw0
    ihave #Hsync := syncLaw_triv (L := L1) cfg c γc g.γb r gic gout γo ⟨cf, hcf⟩
    have hm00 : metaIs D0 (W64 0, W64 0) := (preCreateB_window hpre).1.2.2.2.2.2.2.1
    have hS := hCase1 (WalU.walHardU ℓ γw) (WalU.walHardU ℓ γw) hVseU
      p.N c.cl D0 (W64 0, W64 0) iprop(True) Lk Ir BQ (fun γ => srvPr γr' k0 γ.ph.ls) (fun _ => True)
      (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
      md (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True)) iprop(True) (odb ≠ none)
      1 none (fun _ _ _ => .plain) (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True))
      (fun _ _ => iprop(True)) (fun _ => True) (fun _ _ => iprop(True))
      hlen hdne hcfg hwb hdbo rfl bootQMono_true
      (bornExistHalfT hEx cfg js hs odb D0 hname hdata)
    isimp only [hcl] at Htp
    wp_apply hS $$ [Hfg Hwal HFx Hnew HLB HIr] as %bkl %err Hr
    · iframe Hfg Hwal HFx Hnew
      iframe #
      isplitr; · ipureintro; exact ⟨hm00, (preCreateB_window hpre).1.2.2.2.2.2.2.2⟩
      isplitr; · iintro !> %_ _ Hnc; imodintro; iframe Hnc
      isplitr; · iintro !> %_ _ Hnc; imodintro; iframe Hnc
      isplitr; · itrivial
      isplitr; · ileft; ipureintro; rfl
      isplitr; · itrivial
      isplitr
      · iintro %pr %_ %_ %_ %_ %_ %_ %_ %_ ⟨%hlt, -⟩ - %hpr - - - - -
        subst hpr; exfalso; word
      isplitl [HLB]; · iexact HLB
      isplitl [HIr]; · iexact HIr
      iintro %_; itrivial
    icases Hr with (%he | ⟨%he, Hwal, (⟨Hf, -⟩ | ⟨%pr, %hpr, %bk, %γA, %cil, %d, %Dn, Hbk, -, ⟨%co, Hsn⟩, -⟩)⟩)
    · iapply HΦ; ileft; ipureintro; exact he
    · iexfalso; iexact Hf
    · subst hpr
      iapply HΦ
      iright
      isplitr; · ipureintro; exact he
      iunfold WalU.walHardBU
      iframe Hwal
      iexists DFrac.own 1, bk, DFrac.own 1, (some ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩)
      simp only [snapOptCC]
      iframe Hbk Hsn
      ipureintro; rfl
  · -- **Case 2 (`¬ bkPreImageU D0`, `n = 1`)**: self-contained `bootstrapBackend.wp_proofHard`.
    ihave %hm0 := metaIs_of_dbCert c.γ r D0 $$ HdbD0
    ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
        £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 (fun _ => iprop(True)) (fun _ => iprop(True)) P W Pk
          (.crash (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γo (gqOf γo) rfl (fun _ _ => inferInstance)))
        $$ [Hv Hpc Ho Hlc Hcap Hau]
    · iintro Hpre Hlc1
      ihave Hupd := bornOpenGlueHard cfg c img eqD (atCtxD L1) g γd γf (WLb γf) js hs r odb D0 γo γc Out
        gic gout true Q hdata $$ [Hv Hpc Ho Hlc Hlc1 Hcap Hau]
      · iframe Hs Hv Hpc Ho Hcap Hau
        isplitl [Hlc Hlc1]
        · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
        isplitr
        · iintro !> %hn; rw [hdb] at hn; cases hn
        · simp only [↓reduceIte]; iframe Hlb1; ipureintro; exact hdb
      ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
      · isplitl [Hpre]; · iexact Hpre
        imodintro; itrivial
      iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
        (kbStageIC c g.γb) Out gic gout γo (gqOf γo) (config.snapDirOf cfg.DataDir') hnf rfl
        (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True))
        (fun _ => by iintro -; itrivial) (fun _ => by iintro -; itrivial) (fun _ => iprop(True))
      iframe Hn0 HstK HsyK Hgic Hgout Hupd
    have hname' : hs.cur !! go!"db" = none ↔ (some D0 : Option backend.Data) = none := by rw [← hdb]; exact hname
    ihave #Hcmt := kbStageB_hard_step c γc g.γb r hr0 (storage.openLimit cfg) D0 (metaIdx D0, metaTermOf D0) $$ Hlb1
    have hS := hCase2 (WalU.walHardU ℓ γw) (WalU.walHardU ℓ γw) hVseU
      D0 (metaIdx D0, metaTermOf D0)
      (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
      (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γo (gqOf γo)
      (fun _ => iprop(True)) (fun _ => iprop(True))
      hlen hdne hcfg hdbo hm0
      (bornExistHalf_true (L := L1) hEx cfg js hs D0 hname')
    wp_apply hS $$ [Hfg Hwal HFx Hnew] as %bkl %err Hr
    · iframe Hfg Hwal HFx Hnew
      iframe #
    icases Hr with (%he | ⟨%he, Hwal, %bk, %co, Hbk, Hsn⟩)
    · iapply HΦ; ileft; ipureintro; exact he
    · iapply HΦ
      iright
      isplitr; · ipureintro; exact he
      iunfold WalU.walHardBU
      iframe Hwal
      iexists DFrac.own 1, bk, DFrac.own 1, (some ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩)
      simp only [snapOptCC]
      iframe Hbk Hsn
      ipureintro; rfl


/-- `walU_backendHard_FDBP` for any predicate of the error (p2-su-err). -/
theorem walU_backendHard_FDBPErr (Er : GoInterface → IProp GF)
    (ℓ : WalU.WalLoc) (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hdir : cfg.DedicatedWALDir' = ℓ.dir) (hcl : p.cl = c.cl)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit)
    (hVseW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) (hG := ⟨G, atCtxD L⟩) walSrvMr)
    (hTorn : WalU.walHardU_vse_torn.lawErr (GF := GF) (hG := ⟨G, atCtxD L⟩) Er ℓ)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hCase1 : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ (WPre WPost : IProp GF),
        EtcdGrove.vseZeroErr Er cfg.Logger' cfg.DedicatedWALDir' WPre WPost →
        bootstrapBackend.specHardPreErr Er cfg WPre WPost)
    (hCase2 : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ (WPre WPost : IProp GF),
        EtcdGrove.vseZeroErr Er cfg.Logger' cfg.DedicatedWALDir' WPre WPost →
        bootstrapBackend.specHardErr Er cfg WPre WPost)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] (OC : GName → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    walU.backendHard.specErr Er (WalU.FW ℓ L) { FDB c img eqD p L WLb with openCertU := OC } cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtxD L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS GF := atCtxD L1
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L1⟩
  intro hT hR γw γd ss Q Lk γr k0 Ir
  simp only [WalU.FW, FDB]
  iintro %Φ ⟨#Hpkg, #Hz, %hcfgAll, Hfg, #Hvoff, #Htp, Hlc, Hwal, Hst, Hsn, -, Hau, #Hl, HLB, HIr⟩ HΦ
  obtain ⟨hcfg, hlen, hwd, hdbo, -⟩ := hcfgAll
  have hdne : cfg.DedicatedWALDir' ≠ [] := by rw [hwd]; simp [srvWalDirOf]
  have hnf : cfg.UnsafeNoFsync' = false := hcfg.2.2.2.2.2.2.1
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv, %pv, %hr0, Hpc⟩
  obtain ⟨r, odb⟩ := pv
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', -⟩, -, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, -⟩
  icases (osCallPerm_halves (callKey R c.dd) q).1 $$ Hq with ⟨Hq, -⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, ⟨-, %hfs, %hfit⟩, #Hh, -⟩
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave %eR := dataPin_agreeB g.γR R' R $$ HpR' HpR
  subst R'
  obtain ⟨cf, hcf⟩ := hfs
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  iunfold openLinkB at Hl
  icases Hl with ⟨%hf, #Hlog, #Hlb, #Hlk⟩
  -- (I-L; D67 lead 17, as `dataU.bootstrapBackend_holdsB`) The open's names: the caller's, with the member's storage
  -- registry. Neither `srvPr`, `srvRaftLogInv`, `srvRLogLb` nor `bootLinkCert` reads `reg`.
  let γr' : ReadNames := { γr with raft := { γr.raft with raft := { γr.raft.raft with reg := c.γ.reg } } }
  have hf' : γr'.raft.raft = c.γ ∧ γr'.raft.pre = [] ∧ γr'.raft.ai0 = W64 0 ∧ γr'.kv.c0 = W64 0 := hf
  have eHlog : srvRaftLogInv (GF := GF) γr.raft ⊢ srvRaftLogInv (GF := GF) γr'.raft := BIBase.Entails.rfl
  ihave #Hlog' := eHlog $$ Hlog
  have eHlb : srvRLogLb (GF := GF) γr.raft [] ⊢ srvRLogLb (GF := GF) γr'.raft [] := BIBase.Entails.rfl
  ihave #Hlb' := eHlb $$ Hlb
  have eHlk : bootLinkCert (GF := GF) Lk γr k0 ⊢ bootLinkCert (GF := GF) Lk γr' k0 := BIBase.Entails.rfl
  ihave #Hlk' := eHlk $$ Hlk
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod bornEntryHard c img eqD (atCtxD L1) g γd γf (WLb γf) R q.half r odb Q
    $$ Hnc Hs Hv Hpc HpR Hq Hau
    with ⟨Hnc, Hpc, Hau, %js, %hs, %D0, ⟨%hfile, %hname, %hdata⟩, #HpS, Hdbc, Hcp, Hcase⟩
  imod empty_dsKB_bh (L := L1) γr'.raft r $$ Hlog' with #Hempty
  imod tokQ_alloc (GF := GF) with ⟨%γo, Ho⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D0)) with ⟨%γc, Hcap, -⟩
  let Out : Data → IProp GF := fun D => monoNatLbOwn γc (uint.nat (metaIdx D))
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hgic⟩
  imod saved_pred_alloc (GF := GF) Out DFrac.discard DFrac.valid_discard with ⟨%gout, #Hgout⟩
  imodintro
  iframe Hnc
  have hnd : ∀ J, hs.cur !! go!"db" ≠ some (.dir J) := by
    intro J hJ
    rcases hfile with h | ⟨i, h⟩ <;> rw [h] at hJ <;> cases hJ
  isimp only [hdd] at HpS Hcp
  ihave HFx := existHalfPre_ofU cfg R js q.half hs (by rw [← hdd]; exact hfit) hnd $$ [Hcp Hdbc]
  · iframe Hos Hsi HpS Hcp Hdbc
  let md := openSeedMd c γc g.γb r (kbStageIC c g.γb) Out gic gout γo
  ihave #HstK := kbStageB_stepI (GF := GF) c γc g.γb r
  ihave #HsyK := syncCap_bh (L := L1) c γc g.γb r
  have hVseU := WalU.walHardU_vseErr Er (GF := GF) (hG := hG) hVseW ℓ hTorn cfg.Logger' cfg.DedicatedWALDir' hdir γw
  icases Hcase with (⟨%hpre, Hv⟩ | ⟨⟨%hdb, %hnb⟩, #HdbD0, #Hlb1, Hv⟩)
  · -- **Case 1 (`bkPreImageU D0`, `n = 0`)**: the guarded pre-image boot `bootstrapBackend.wp_proofHardPre`; its
    -- commits keep a pre-image, so `kbStageB`'s step on pre-images (`kbStageB_pre_step`) is the commit law.
    ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
        £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 (fun _ => iprop(True)) (fun _ => iprop(True)) P W Pk
          (.crash (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γo (gqOf γo) rfl (fun _ _ => inferInstance)))
        $$ [Hv Hpc Ho Hlc Hcap Hau]
    · iintro Hpre Hlc1
      ihave Hupd := bornOpenGlueHard cfg c img eqD (atCtxD L1) g γd γf (WLb γf) js hs r odb D0 γo γc Out
        gic gout false Q hdata $$ [Hv Hpc Ho Hlc Hlc1 Hcap Hau]
      · iframe Hs Hv Hpc Ho Hcap Hau
        isplitl [Hlc Hlc1]
        · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
        isplitr
        · iintro !> %hn
          have he : D0 = ∅ := by
            rcases hdata with h | ⟨-, h⟩
            · rw [hn] at h; cases h
            · exact h
          rw [he, ← hf'.1]; iexact Hempty
        · simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; exact hpre
      ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
      · isplitl [Hpre]; · iexact Hpre
        imodintro; itrivial
      iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
        (kbStageIC c g.γb) Out gic gout γo (gqOf γo) (config.snapDirOf cfg.DataDir') hnf rfl
        (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True))
        (fun _ => by iintro -; itrivial) (fun _ => by iintro -; itrivial) (fun _ => iprop(True))
      iframe Hn0 HstK HsyK Hgic Hgout Hupd
    ihave #Hcmt := kbStageB_pre_step c γc g.γb r hr0 (storage.openLimit cfg)
    have hS := hCase1 (WalU.walHardU ℓ γw) (WalU.walHardU ℓ γw) hVseU
      D0 (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
      (fun b => iprop(⌜(b = false → D0 = ∅) ∧ (b = true → odb ≠ none)⌝ ∗ (fun _ => iprop(True)) b))
      (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γo (gqOf γo)
      (fun _ => iprop(True)) (fun _ => iprop(True))
      hlen hdne hcfg hdbo hpre.2
      (bornExistHalfT hEx cfg js hs odb D0 hname hdata)
    wp_apply hS $$ [Hfg Hwal HFx Hnew] as %bkl %err Hr
    · iframe Hfg Hwal HFx Hnew
      iframe #
      -- `bkPreImageU` is `bkImage.bkPreImage`
      iintro !> %Dl %Dn %S %h HK
      iapply Hcmt $$ %Dl %Dn %S [] HK
      ipureintro; exact h
    icases Hr with (He | ⟨%he, Hwal, %bk, %co, Hbk, Hsn⟩)
    · iapply HΦ; ileft; iexact He
    · iapply HΦ
      iright
      isplitr; · ipureintro; exact he
      iunfold WalU.walHardBU
      iframe Hwal
      iexists DFrac.own 1, bk, DFrac.own 1, (some ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩)
      simp only [snapOptCC]
      iframe Hbk Hsn
      ipureintro; rfl
  · -- **Case 2 (`¬ bkPreImageU D0`, `n = 1`)**: self-contained `bootstrapBackend.wp_proofHard`.
    ihave %hm0 := metaIs_of_dbCert c.γ r D0 $$ HdbD0
    ihave Hnew : iprop(bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs -∗
        £ 1 -∗ ∀ (P : BParams) (W Pk : BNames → IProp GF),
        newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 (fun _ => iprop(True)) (fun _ => iprop(True)) P W Pk
          (.crash (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γo (gqOf γo) rfl (fun _ _ => inferInstance)))
        $$ [Hv Hpc Ho Hlc Hcap Hau]
    · iintro Hpre Hlc1
      ihave Hupd := bornOpenGlueHard cfg c img eqD (atCtxD L1) g γd γf (WLb γf) js hs r odb D0 γo γc Out
        gic gout true Q hdata $$ [Hv Hpc Ho Hlc Hlc1 Hcap Hau]
      · iframe Hs Hv Hpc Ho Hcap Hau
        isplitl [Hlc Hlc1]
        · iapply (lc_split (n := 3) (m := 1)).2; iframe Hlc Hlc1
        isplitr
        · iintro !> %hn; rw [hdb] at hn; cases hn
        · simp only [↓reduceIte]; iframe Hlb1; ipureintro; exact hdb
      ihave Hn0 := existHalfPre_openU cfg js hs (fun _ => iprop(True)) hfile $$ [Hpre]
      · isplitl [Hpre]; · iexact Hpre
        imodintro; itrivial
      iapply dataOpen0KC cfg js hs D0 (kbStageB c γc g.γb r) (fun _ _ => inferInstance)
        (kbStageIC c g.γb) Out gic gout γo (gqOf γo) (config.snapDirOf cfg.DataDir') hnf rfl
        (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True))
        (fun _ => by iintro -; itrivial) (fun _ => by iintro -; itrivial) (fun _ => iprop(True))
      iframe Hn0 HstK HsyK Hgic Hgout Hupd
    have hname' : hs.cur !! go!"db" = none ↔ (some D0 : Option backend.Data) = none := by rw [← hdb]; exact hname
    ihave #Hcmt := kbStageB_hard_step c γc g.γb r hr0 (storage.openLimit cfg) D0 (metaIdx D0, metaTermOf D0) $$ Hlb1
    have hS := hCase2 (WalU.walHardU ℓ γw) (WalU.walHardU ℓ γw) hVseU
      D0 (metaIdx D0, metaTermOf D0)
      (bootstrapBackend.existHalfPre (dataBkPath cfg) (.only [go!"db"]) js (1 : Qp).half hs)
      (kbStageB c γc g.γb r) (kbStageIC c g.γb) Out gic gout γo (gqOf γo)
      (fun _ => iprop(True)) (fun _ => iprop(True))
      hlen hdne hcfg hdbo hm0
      (bornExistHalf_true (L := L1) hEx cfg js hs D0 hname')
    wp_apply hS $$ [Hfg Hwal HFx Hnew] as %bkl %err Hr
    · iframe Hfg Hwal HFx Hnew
      iframe #
    icases Hr with (He | ⟨%he, Hwal, %bk, %co, Hbk, Hsn⟩)
    · iapply HΦ; ileft; iexact He
    · iapply HΦ
      iright
      isplitr; · ipureintro; exact he
      iunfold WalU.walHardBU
      iframe Hwal
      iexists DFrac.own 1, bk, DFrac.own 1, (some ⟨none, some ⟨co, some (W64 0), some (W64 0), []⟩, []⟩)
      simp only [snapOptCC]
      iframe Hbk Hsn
      ipureintro; rfl

/-- **Discharge W02 `walU.backendHard.spec` at `WalU.FW ℓ L` and `FDB c img eqD p L` without the open certificate**
(codex-1 #92 7700686168, 7700710647): `walU_backendHard_FDB` with Case 1 over the guarded pre-image boot.
* Case 1 (`bkPreImageU D0`): `hCase1` (`bootstrapBackend.wp_proofHardPre`) + `kbStageB_pre_step`; the open
  certificate (`D.openCertU`) is not used: the store's facade at any `openCertU := OC`.
* Case 2 (`¬ bkPreImageU D0`): `hCase2` (`bootstrapBackend.wp_proofHard`) + `kbStageB_hard_step`.
Both arms use `WalU.walHardU_vse` on `WalU.walHardU ℓ γw` and return `WalU.walHardBU ℓ γw bkl` on success. -/
theorem walU_backendHard_FDBP
    (ℓ : WalU.WalLoc) (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (hL : L.goose_go_local_context = lctx)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (hdir : cfg.DedicatedWALDir' = ℓ.dir) (hcl : p.cl = c.cl)
    (hwb : p.N + 7 + bootWB ≤ backend.wbInit)
    (hVseW : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) (hG := ⟨G, atCtxD L⟩) walSrvMr)
    (hTorn : WalU.walHardU_vse_torn.law (GF := GF) (hG := ⟨G, atCtxD L⟩) ℓ)
    (hEx : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      EtcdGrove.bootstrapBackend.existHalfIff.law (GF := GF))
    (hCase1 : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ (WPre WPost : IProp GF),
        ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
          {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
        bootstrapBackend.specHardPre cfg WPre WPost)
    (hCase2 : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ (WPre WPost : IProp GF),
        ({{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗ WPre }}
          (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
            (Val #cfg.DedicatedWALDir'))
          {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
            WPost ∗ (⌜err ≠ GoInterface.nil⌝ ∨
              ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
                ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) →
        bootstrapBackend.specHard cfg WPre WPost)
    (WLb : GName → Nat → IProp GF := fun γf =>
      letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] (OC : GName → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    walU.backendHard.spec (WalU.FW ℓ L) { FDB c img eqD p L WLb with openCertU := OC } cfg := by
  obtain ⟨L1, rfl⟩ : ∃ L1, L = atCtxD L1 := ⟨L, by cases L; subst hL; rfl⟩
  letI : GooseLocalGS GF := atCtxD L1
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L1⟩
  intro hT0 hR0
  exact walU_backendHard_FDBPErr errNe ℓ c img eqD p (atCtxD L1) rfl cfg hdd hdir hcl hwb
    (by intros; exact wal.ValidSnapshotEntries.specErr_errNe hVseW) (WalU.walHardU_vse_torn.lawErr_errNe hTorn) hEx
    (fun WPre WPost h => by intro hT hR; exact hCase1 WPre WPost (EtcdGrove.vseZero_of_err h))
    (fun WPre WPost h => by intro hT hR; exact hCase2 WPre WPost (EtcdGrove.vseZero_of_err h)) WLb OC

end bh

end Skel
end etcd_dist
end EtcdGrove
end Perennial
