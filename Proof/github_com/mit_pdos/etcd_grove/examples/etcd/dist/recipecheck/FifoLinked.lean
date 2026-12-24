/- The prefix scan is sorted by key. Dequeue may therefore have claimed
either record, including when their modification revisions tie. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QueueSurvivorLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipecheck

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck.Assumptions]

theorem checkFIFO.wp_proof (got : GoString) (px py pw : Loc) (x y it w : EtcdKv)
    (hgot : got = it.value)
    (hclaim : (it = x ∧ w = y ∧ sint.Z x.modRev ≤ sint.Z y.modRev) ∨
      (it = y ∧ w = x ∧ sint.Z y.modRev ≤ sint.Z x.modRev)) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.recipecheck ∗
      levelTok 0 ∗ kvValAt px x ∗ kvValAt py y ∗ kvValAt pw w }}
    (App (App (App (App (Val (@! checkFIFO)) (Val #got)) (Val #px)) (Val #py)) (Val #pw))
  {{ RET #true; levelTok 0 }} := by
  wp_start as ⟨Hlt, #Hx, #Hy, #Hw⟩
  iunfold kvValAt at Hx Hy Hw
  icases Hx with ⟨%kx, %vx, #Hxk, #Hxks, -, #Hxm, -, #Hxv, #Hxvs, -⟩
  icases Hy with ⟨%ky, %vy, #Hyk, #Hyks, -, #Hym, -, #Hyv, #Hyvs, -⟩
  icases Hw with ⟨%kw, %vw, #Hwk, #Hwks, -, #Hwm, -⟩
  wp_auto
  wp_apply wp_bytes_to_string kw w.key DFrac.discard $$ [$Hwks] as -
  wp_apply wp_bytes_to_string ky y.key DFrac.discard $$ [$Hyks] as -
  wp_if_destruct
  wp_apply wp_bytes_to_string vx x.value DFrac.discard $$ [$Hxvs] as -
  wp_if_destruct
  wp_if_destruct
  · iapply HΦ; iexact Hlt
  all_goals
    rcases hclaim with ⟨rfl, rfl, hle⟩ | ⟨rfl, rfl, hle⟩
    · exfalso; grind
    wp_apply wp_bytes_to_string kw w.key DFrac.discard $$ [$Hwks] as -
    wp_apply wp_bytes_to_string kx w.key DFrac.discard $$ [$Hxks] as -
    wp_apply wp_bytes_to_string vy it.value DFrac.discard $$ [$Hyvs] as -
    rw [decide_eq_true hgot]
    wp_auto
    rw [decide_eq_true hle]
    wp_auto
    iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.recipecheck
