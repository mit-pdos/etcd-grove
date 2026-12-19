/- One Maintenance round. Keep the clients paired with their endpoints so
even the independently chosen alarm check gets a client for a member. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCount

@[expose] public section

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

def maintMembers (Ready : Loc → GoString → IProp GF) (clis eps : GoSlice) : IProp GF :=
  iprop(∃ (cs : List Loc) (addrs : List GoString),
    clis ↦*□ cs ∗ eps ↦*□ addrs ∗ ⌜cs ≠ []⌝ ∗
    ([∗list] c;ep ∈ cs;addrs, Ready c ep))

instance maintMembers_persistent (Ready : Loc → GoString → IProp GF)
    [∀ c ep, Persistent (Ready c ep)] (clis eps : GoSlice) :
    Persistent (maintMembers Ready clis eps) := by
  unfold maintMembers; infer_instance

abbrev maintOpSpec (Ready : Loc → GoString → IProp GF) (op : GoString) : Prop :=
  ∀ (clis eps : GoSlice) (cnt : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ maintMembers Ready clis eps ∗ isMaintCount cnt }}
    (App (App (App (Val (@! op)) (Val #clis)) (Val #eps)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

abbrev alarmCheck.spec (Ready : Loc → GoString → IProp GF) : Prop :=
  ∀ (cl : Loc) (ep : GoString) (cnt : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
    levelTok 0 ∗ Ready cl ep ∗ isMaintCount cnt }}
    (App (App (Val (@! client.alarmCheck)) (Val #cl)) (Val #cnt))
  {{ RET #(); levelTok 0 }}

theorem maintRound.wp_proof (Ready : Loc → GoString → IProp GF)
    [∀ c ep, Persistent (Ready c ep)]
    (wp_pick : pickInt.spec (GF := GF) (hG := hG))
    (wp_defrag : maintOpSpec Ready client.defragOne)
    (wp_hash : maintOpSpec Ready client.hashCheck)
    (wp_alarm : alarmCheck.spec Ready) :
    maintOpSpec Ready client.maintRound := by
  intro clis eps cnt
  wp_start as ⟨Hlt, #Hcs, #Hcnt⟩
  wp_auto
  wp_apply wp_pick as %kind -
  wp_if_destruct
  · wp_apply wp_defrag clis eps cnt $$ [$Hlt $Hcs $Hcnt] as Hlt
    iapply HΦ; iexact Hlt
  wp_if_destruct
  · wp_apply wp_hash clis eps cnt $$ [$Hlt $Hcs $Hcnt] as Hlt
    iapply HΦ; iexact Hlt
  iunfold maintMembers at Hcs
  icases Hcs with ⟨%cs, %addrs, #Hsl, -, %Hne, #Hready⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Heq := BigSepL2.bigSepL2_length (Φ := fun _ c ep => Ready c ep)
    (l1 := cs) (l2 := addrs) $$ Hready
  wp_apply wp_pick clis.len as %n %Hn
  have hpos : cs.length ≠ 0 := fun h => Hne (List.eq_nil_of_length_eq_zero h)
  have hlt := Hn.2.1 (by word)
  have hidx : sint.nat n < cs.length := by word
  have hidx' : sint.nat n < addrs.length := by omega
  obtain ⟨cl, hc⟩ : ∃ cl, cs[sint.nat n]? = some cl := ⟨_, List.getElem?_eq_getElem hidx⟩
  obtain ⟨ep, he⟩ : ∃ ep, addrs[sint.nat n]? = some ep := ⟨_, List.getElem?_eq_getElem hidx'⟩
  ihave #Hcl := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => Ready c ep) hc he $$ Hready
  rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z clis.len from ⟨Hn.1, hlt⟩)]
  wp_apply wp_load_slice_index clis (sint.Z n) cs DFrac.discard cl Hn.1 $$ [$Hsl] as -
  · ipureintro; exact hc
  wp_apply wp_alarm cl ep cnt $$ [$Hlt $Hcl $Hcnt] as Hlt
  iapply HΦ; iexact Hlt

end
end etcd_dist_client
end EtcdGrove
end Perennial
