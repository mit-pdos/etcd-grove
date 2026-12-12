/- Lean-first (no Rocq counterpart).

**The running backend's payload at the actual pair and the live stage** (v6.1 item 2 and step 5's first test, data
side; I-L, I-B). This replaces `dsKBStrict`'s universal implication (every pair passing the weak predicate certified
strict) with evidence indexed by the actual durable and pending data `(Dl, Dn)` and by the stage `n` the commit owner
reads off its own share. `kbStageB c γf γb r Dl Dn` is the commit owner's share `monoNatAuthOwn γb ½ n` of the data's
stage (the born store holds the other half), D10's payload with its rows at the live guard `n < 2` (`dsKBP`), and the
floor. The shapes are those of the Start lead's probe (`member-start/T1Stage.lean`), over the real payload (`dsKB`'s
committed bound and images, `bornFloor`). The steps:

* `kbStageB_open` (0 → 1, the fresh boot open, rest → ropen): both shares move; mints `bootOpened`;
* `kbStageB_step` (a commit, `kbStepI`'s shape): the producer's certificate at the live share, `dsICP c.γ (n < 2)`,
  is an obligation discharged once, at the commit, at the stage it reads (at 2 it owes the strict row);
* `kbStageB_narrow` (1 → 2, `Start`): both shares and both actual rows at one step, given the network's image of
  each actual datum; mints `bootClosed`;
* `kbStageB_crash` (either cut): beside any surviving WAL `w'` whose guard `□ (⌜¬ noRecord w'⌝ → bootClosed γb)` holds,
  the payload's rows are `dbCertAt` at `w'` (strict at a retained record), with no other share.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend
open Perennial.EtcdGrove.Skel.Model (Img)

section stage
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-L, I-B) **D10's payload with its rows at the guard `o`** (`dsKB` at `o = True`). -/
def dsKBP (γ : SrvRaft) (o : Prop) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img skelP C (dataOf Dl) ∧ Img skelP C (dataOf Dn) ∧ uint.nat (metaIdx Dl) ≤ uint.nat (metaIdx Dn)⌝ ∗
    dbCertP γ o r Dl ∗ dbCertP γ o r Dn ∗ (⌜Dn ≠ Dl⌝ → dbCertP γ o none Dn))

/-- (I-L, I-B) **A commit's certificate at the guard `o`** (`dsIC` at `o = True`). -/
def dsICP (γ : SrvRaft) (o : Prop) (Dn S : backend.Data) : IProp GF :=
  iprop(∃ C : List LogEntry, skelClb γ.cl C ∗
    ⌜Img skelP C (dataOf S) ∧ uint.nat (metaIdx Dn) ≤ uint.nat (metaIdx S)⌝ ∗ dbCertP γ o none S)

/-- (I-L, I-B, I-S; v6.1 item 2) **The running backend's payload at the actual pair `(Dl, Dn)` and the live stage**:
the commit owner's share of the data's stage at `n`, D10's payload with its rows at `n < 2`, and the floor. -/
def kbStageB (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) : IProp GF :=
  iprop(∃ n : Nat, monoNatAuthOwn γb (1 : Qp).half n ∗ dsKBP c.γ (n < 2) r Dl Dn ∗ bornFloor γf Dl Dn)

theorem dbCertP_none_r (γ : SrvRaft) (o : Prop) (r : Option Nat) (D : backend.Data) :
    dbCertP (GF := GF) γ o none D ⊢ dbCertP γ o r D := by
  unfold dbCertP
  exact sep_mono .rfl (sep_mono .rfl (dsRt_none γ.cl r D))

theorem dsKBP_mono (γ : SrvRaft) {o o' : Prop} (h : o → o') (r : Option Nat) (Dl Dn : backend.Data) :
    dsKBP (GF := GF) γ o r Dl Dn ⊢ dsKBP γ o' r Dl Dn := by
  iintro H
  iunfold dsKBP at H
  icases H with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  iunfold dsKBP
  iexists C
  iframe Hc
  isplitr; · ipureintro; exact hI
  isplitr; · iapply dbCertP_mono γ h r Dl $$ Hl
  isplitr; · iapply dbCertP_mono γ h r Dn $$ Hn
  iintro %hne
  ihave #Hx := Hnn $$ %hne
  iapply dbCertP_mono γ h none Dn $$ Hx

/-- The weak payload is the payload at an open guard. -/
theorem dsKBP_of_dsKB (γ : SrvRaft) {o : Prop} (ho : o) (r : Option Nat) (Dl Dn : backend.Data) :
    dsKB (GF := GF) γ r Dl Dn ⊢ dsKBP γ o r Dl Dn := by
  iintro H
  iunfold dsKB at H
  icases H with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  iunfold dsKBP
  iexists C
  iframe Hc
  isplitr; · ipureintro; exact hI
  isplitr; · iapply (dbCertP_true γ ho r Dl).2 $$ Hl
  isplitr; · iapply (dbCertP_true γ ho r Dn).2 $$ Hn
  iintro %hne
  ihave #Hx := Hnn $$ %hne
  iapply (dbCertP_true γ ho none Dn).2 $$ Hx

/-- **(1) The fresh boot open** (0 → 1, rest → ropen): the store's whole stage authority at 0 and the open's weak
payload at `(D, D)` give the store's share at 1, the commit owner's payload `kbStageB` at 1, and `bootOpened`. -/
theorem kbStageB_open (c : DataNU) (γf γb : GName) (r : Option Nat) (D : backend.Data) :
    monoNatAuthOwn (GF := GF) γb 1 0 ∗ dsKBF c γf r D D ==∗
      monoNatAuthOwn γb (1 : Qp).half 1 ∗ kbStageB c γf γb r D D ∗ bootOpened γb := by
  iintro ⟨Ha, HK⟩
  imod (mono_nat_own_update (GF := GF) (γ := γb) 1 (by omega)) $$ Ha with ⟨Ha, #Hl⟩
  have hsp := ((monoNatAuthOwn_fractional (GF := GF) γb 1).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  ihave ⟨H1, H2⟩ := hsp.1 $$ Ha
  iunfold dsKBF at HK
  icases HK with ⟨HK, Hf⟩
  ihave HK := dsKBP_of_dsKB c.γ (o := 1 < 2) (by omega) r D D $$ HK
  imodintro
  iframe H1
  isplitl [H2 HK Hf]
  · iunfold kbStageB
    iexists 1
    iframe H2 HK Hf
  · iunfold bootOpened; iexact Hl

/-- **(2) A commit** (`kbStepI`'s shape at the live stage, the provenance kept as `dsKB_step`'s): the producer's obligation is a certificate at the guard of
the stage it reads off the commit owner's share (`dsICP c.γ (n < 2) Dn S`), given once at the commit; the pending data
becomes durable, `S` pending, the floor kept. -/
theorem kbStageB_step (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn S : backend.Data) :
    kbStageB (GF := GF) c γf γb r Dl Dn -∗
      (∀ n : Nat, monoNatAuthOwn γb (1 : Qp).half n -∗ monoNatAuthOwn γb (1 : Qp).half n ∗ dsICP c.γ (n < 2) Dn S) ==∗
      kbStageB c γf γb r Dn S := by
  iintro HK HP
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, Hf⟩
  icases HP $$ %n Ha with ⟨Ha, Hic⟩
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hM, #Hl, #Hn, #Hnn⟩
  iunfold dsICP at Hic
  icases Hic with ⟨%C', #Hc', ⟨%hI, %hle⟩, #HS0⟩
  ihave #HS := dbCertP_none_r c.γ (n < 2) r S $$ HS0
  have hlaw : ⊢ skelClb (GF := GF) c.γ.cl C -∗ skelClb c.γ.cl C' -∗ ⌜C <+: C' ∨ C' <+: C⌝ :=
    skelK_Clb_cmp (GF := GF) c.γ.cl C C'
  icases hlaw $$ Hc Hc' with %hcmp
  iunfold bornFloor at Hf
  icases Hf with ⟨%f, Hf, %hf⟩
  imodintro
  iunfold kbStageB
  iexists n
  iframe Ha
  isplitr [Hf]
  · iunfold dsKBP
    obtain ⟨hl, hn, ho⟩ := hM
    by_cases hS : S = Dn
    · subst hS
      iexists C; iframe Hc; isplitr
      · ipureintro; exact ⟨hn, hn, Nat.le_refl _⟩
      · isplitl; iexact Hn; isplitl; iexact Hn
        iintro %h; exact absurd rfl h
    · rcases hcmp with hp | hp
      · iexists C'; iframe Hc'; isplitr
        · ipureintro; exact ⟨Skel.Model.Img_prefix hp hn, hI, hle⟩
        · isplitl; iexact Hn; isplitl; iexact HS
          iintro -; iexact HS0
      · iexists C; iframe Hc; isplitr
        · ipureintro; exact ⟨hn, Skel.Model.Img_prefix hp hI, hle⟩
        · isplitl; iexact Hn; isplitl; iexact HS
          iintro -; iexact HS0
  · iunfold bornFloor
    iexists f; iframe Hf
    ipureintro; exact ⟨hf.2, Nat.le_trans hf.2 hle⟩

/-- The network's image of the datum closes its row at any guard (the membership and raft-term rows kept). -/
theorem dbCertP_img_close (γ : SrvRaft) {o : Prop} (o' : Prop) (r : Option Nat) (D : backend.Data) :
    srvImageOn (GF := GF) γ (metaIdx D) D -∗ dbCertP γ o r D -∗ dbCertP γ o' r D := by
  iintro #Hi #Hc
  unfold dbCertP
  icases Hc with ⟨-, #Hm, #Hr⟩
  iframe Hm Hr; ileft; iexact Hi

/-- **(3) The narrowing** (1 → 2, `Start`): the store's share at 1 and the payload at the actual pair, with the
network's image of each actual datum, move both shares and both rows at one step; mints `bootClosed`. -/
theorem kbStageB_narrow (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data) :
    monoNatAuthOwn (GF := GF) γb (1 : Qp).half 1 -∗ kbStageB c γf γb r Dl Dn -∗
      srvImageOn c.γ (metaIdx Dl) Dl -∗ srvImageOn c.γ (metaIdx Dn) Dn ==∗
      monoNatAuthOwn γb (1 : Qp).half 2 ∗ kbStageB c γf γb r Dl Dn ∗ bootClosed γb := by
  iintro Hs HK #Hil #Hin
  iunfold kbStageB at HK
  icases HK with ⟨%n, Hc, HK, Hf⟩
  ihave %hag := monoNatAuthOwn_agree γb _ _ n 1 $$ Hc Hs
  obtain ⟨-, rfl⟩ := hag
  have hsp := ((monoNatAuthOwn_fractional (GF := GF) γb 1).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp
  ihave Ha := hsp.2 $$ [Hs Hc]
  · iframe Hs Hc
  imod (mono_nat_own_update (GF := GF) (γ := γb) 2 (by omega)) $$ Ha with ⟨Ha, #Hb⟩
  have hsp2 := ((monoNatAuthOwn_fractional (GF := GF) γb 2).fractional (1 : Qp).half (1 : Qp).half)
  rw [Qp.half_add_half] at hsp2
  ihave ⟨H1, H2⟩ := hsp2.1 $$ Ha
  iunfold dsKBP at HK
  icases HK with ⟨%C, #Hc, %hI, #Hl, #Hn, #Hnn⟩
  imodintro
  iframe H1
  isplitl [H2 Hf]
  · iunfold kbStageB
    iexists 2
    iframe H2 Hf
    iunfold dsKBP
    iexists C
    iframe Hc
    isplitr; · ipureintro; exact hI
    isplitr; · iapply dbCertP_img_close c.γ (2 < 2) r Dl $$ Hil Hl
    isplitr; · iapply dbCertP_img_close c.γ (2 < 2) r Dn $$ Hin Hn
    iintro %hne
    ihave #Hx := Hnn $$ %hne
    iapply dbCertP_img_close c.γ (2 < 2) none Dn $$ Hin Hx
  · iunfold bootClosed; iexact Hb

/-- **(4) The payload at a crash, either cut**: beside a surviving WAL `w'` whose guard holds, the payload's rows at
the actual pair are `dbCertAt` at `w'` (the commit owner's share alone decides: at a retained record the stage is 2 and
the rows strict, `dbCertAt_saved`; at the empty cut the boot window may stay open). -/
theorem kbStageB_crash (c : DataNU) (γf γb : GName) (r : Option Nat) (Dl Dn : backend.Data)
    (w' : Perennial.EtcdGrove.Robust.WalAbs) :
    kbStageB (GF := GF) c γf γb r Dl Dn -∗ □ (⌜¬ noRecord w'⌝ → bootClosed γb) -∗
      dsKBP c.γ (noRecord w') r Dl Dn ∗ bornFloor γf Dl Dn := by
  iintro HK #Hw
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, HK, Hf⟩
  ihave %hn := bootBit_noRecord γb _ n w' $$ [Ha]
  · iframe Ha Hw
  iframe Hf
  iapply dsKBP_mono c.γ hn r Dl Dn $$ HK

end stage

end Skel
end etcd_dist
end EtcdGrove
end Perennial
