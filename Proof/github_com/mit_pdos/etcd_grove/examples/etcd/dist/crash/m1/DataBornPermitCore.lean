/- The server cell's linear permission for a running member's database name. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend

section permission
variable {GF : BundledGFunctors} [AllG GF]

/-- Everything needed to return the borrowed backend shares. The four
names identify the shares even if the full backend records differ. -/
abbrev RunLoanB := RunNamesB × Ino × Ino × Data × Gen × Qp × Qp × Qp

def runLoanIdB (γB : BNames) (J cur : Ino) (Dc : Data) (gd : Gen) (qo qg qs : Qp) : RunLoanB :=
  (runNamesB γB, J, cur, Dc, gd, qo, qg, qs)

/-- Use the member's floor name across backend replacements. The slot
name encodes the permission name, independently of the slot's contents. -/
def runPermPartB (γf : GName) (q : Qp) (a : Option RunLoanB) : IProp GF :=
  iprop(∃ p : GName, ⌜pinAtF γf p⌝ ∗ ghostVar (gqOf p) q a)

def runPermitB (γf : GName) : IProp GF := runPermPartB γf 1 none

def runReceiptB (γf : GName) (a : RunLoanB) : IProp GF :=
  runPermPartB γf (1 : Qp).half (some a)

instance runPermPartB_timeless (γf : GName) (q : Qp) (a : Option RunLoanB) :
    Timeless (runPermPartB (GF := GF) γf q a) := by
  unfold runPermPartB; infer_instance

instance runReceiptB_timeless (γf : GName) (a : RunLoanB) :
    Timeless (runReceiptB (GF := GF) γf a) := by
  unfold runReceiptB; infer_instance

/-- The floor and WAL pin allocation with one additional output for
the server cell. Neither the boot code nor the WAL pin changes shape. -/
theorem alloc_gnAtB_permit [GooseExts] (g : DataGB) (f0 : Nat) :
    ⊢ |==> ∃ γf : GName, ⌜gnAtB g γf⌝ ∗ monoNatAuthOwn (GF := GF) γf 1 f0 ∗
        monoNatLbOwn (GF := GF) γf f0 ∗ walPinPend (GF := GF) γf ∗ runPermitB (GF := GF) γf := by
  iintro
  imod ghostVar_alloc (GF := GF) (none : Option RunLoanB) with ⟨%γ, Hpermit⟩
  imod dghostVar_alloc_strong (GF := GF) (none : Option (GName × GName))
    (fun p => ∃ k, p = gnEnc γ k) (gnEnc_infinite γ) with ⟨%p, %hp, Hpend⟩
  imod mono_nat_own_alloc_strong (GF := GF) (fun γf => ∃ k, γf = gnEnc g.code (gnEnc p k)) f0
    (pinAtF_infinite_at g.code p) with ⟨%γf, %hgp, Hauth, #Hlb⟩
  obtain ⟨k, hk⟩ := hgp
  have hpin : pinAtF γf p := ⟨g.code, k, hk⟩
  ihave Hwal := walPinPend_of hpin $$ Hpend
  imodintro
  iexists γf
  iframe Hauth Hlb Hwal
  isplitr; · ipureintro; exact ⟨gnEnc p k, hk⟩
  unfold runPermitB runPermPartB
  iexists p
  isplitr; · ipureintro; exact hpin
  obtain ⟨j, rfl⟩ := hp
  rw [gqOf_gnEnc]
  iexact Hpermit

theorem runPermitB_lend (γf : GName) (a : RunLoanB) :
    ⊢ runPermitB (GF := GF) γf ==∗ runReceiptB γf a ∗ runReceiptB γf a := by
  unfold runPermitB runReceiptB runPermPartB
  iintro ⟨%p, %hp, Hg⟩
  imod ghostVar_update (some a) (gqOf p) _ $$ Hg with Hg
  icases (ghostVar_split_half _ 1 _).1 $$ Hg with ⟨H1, H2⟩
  imodintro
  isplitl [H1]
  · iexists p; iframe H1; ipureintro; exact hp
  iexists p; iframe H2; ipureintro; exact hp

theorem runPermitB_excludes [GooseExts] (γf : GName) (a : RunLoanB) :
    runPermitB (GF := GF) γf ∗ runReceiptB γf a ⊢ False := by
  unfold runPermitB runReceiptB runPermPartB
  iintro ⟨⟨%p, %hp, H1⟩, %p', %hp', H2⟩
  obtain rfl := pinAtF_uniq hp hp'
  ihave %he := ghostVar_agree (gqOf p) _ _ _ _ $$ H1 H2
  cases he

theorem runPermitB_return [GooseExts] (γf : GName) (a a' : RunLoanB) :
    ⊢ runReceiptB (GF := GF) γf a ∗ runReceiptB γf a' ==∗ ⌜a = a'⌝ ∗ runPermitB γf := by
  unfold runPermitB runReceiptB runPermPartB
  iintro ⟨⟨%p, %hp, H1⟩, %p', %hp', H2⟩
  obtain rfl := pinAtF_uniq hp hp'
  ihave %he := ghostVar_agree (gqOf p) _ _ _ _ $$ H1 H2
  obtain rfl := Option.some.inj he
  ihave Hg := (ghostVar_split_half (gqOf p) 1 _).2 $$ [$H1 $H2]
  imod ghostVar_update (none : Option RunLoanB) (gqOf p) _ $$ Hg with Hg
  imodintro
  isplitr; · ipureintro; rfl
  iexists p; iframe Hg; ipureintro; exact hp

instance runPermitB_timeless (γf : GName) : Timeless (runPermitB (GF := GF) γf) := by
  unfold runPermitB; infer_instance

end permission
end Perennial.EtcdGrove.etcd_dist.Skel
