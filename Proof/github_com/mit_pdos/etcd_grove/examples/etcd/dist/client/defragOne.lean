/- Each defragmentation uses the endpoint that the selected client was
created for. Only a successful reply increments the counter. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintCalls
public import Perennial.Spec.context.Background
public import Spec.context.WithTimeoutBackground
public import Spec.context.ErrAny
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option maxHeartbeats 1200000 in
theorem defragOne.wp_proof (R : Loc → GoString → IProp GF)
    [∀ mp ep, Persistent (R mp ep)]
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (wp_pick : pickInt.spec (GF := GF) (hG := hG))
    (wp_Background : context.Background.spec (GF := GF) (hG := hG))
    (hWT : context.WithTimeoutBackground.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (wp_Defragment : defragmentCall R)
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    maintOpSpec (maintClient R) client.defragOne := by
  intro clis eps cnt
  wp_start as ⟨Hlt, #Hcs, #Hcnt⟩
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold maintMembers at Hcs
  icases Hcs with ⟨%cs, %addrs, #Hsl, #Heps, %Hne, #Hready⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave %Heplen := ownSlice_len _ _ _ $$ Heps
  ihave %Heq := BigSepL2.bigSepL2_length (Φ := fun _ c ep => maintClient R c ep)
    (l1 := cs) (l2 := addrs) $$ Hready
  wp_auto
  wp_apply wp_pick eps.len as %n %Hn
  have hpos : cs.length ≠ 0 := fun h => Hne (List.eq_nil_of_length_eq_zero h)
  have hlt := Hn.2.1 (by word)
  have hidx : sint.nat n < cs.length := by word
  have hidx' : sint.nat n < addrs.length := by omega
  obtain ⟨cl, hc⟩ : ∃ cl, cs[sint.nat n]? = some cl := ⟨_, List.getElem?_eq_getElem hidx⟩
  obtain ⟨ep, he⟩ : ∃ ep, addrs[sint.nat n]? = some ep := ⟨_, List.getElem?_eq_getElem hidx'⟩
  ihave #Hcl := BigSepL2.bigSepL2_lookup (Φ := fun _ c ep => maintClient R c ep) hc he $$ Hready
  iunfold maintClient at Hcl
  icases Hcl with ⟨%mp, #Hfield, #HR⟩
  wp_apply wp_Background
  wp_apply (client.wp_WithTimeout_bg hWT wp_ErrAny hAs _) $$ []
    as %ctx %cd %cancel ⟨#Hcancel, #Hctx, #Hce, -⟩
  (try wp_auto)
  rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z eps.len from ⟨Hn.1, by word⟩)]
  wp_apply wp_load_slice_index eps (sint.Z n) addrs DFrac.discard ep Hn.1 $$ [$Heps] as -
  · ipureintro; exact he
  (try wp_auto)
  rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z clis.len from ⟨Hn.1, by word⟩)]
  wp_apply wp_load_slice_index clis (sint.Z n) cs DFrac.discard cl Hn.1 $$ [$Hsl] as -
  · ipureintro; exact hc
  wp_method_call
  (try wp_auto)
  wp_apply wp_Defragment mp ep ctx cd $$ [$Hlt] as %resp %err Hlt
  · iframe #
  wp_apply Hcancel
  cases err with
  | ok _ =>
    wp_auto
    iapply HΦ; iexact Hlt
  | nil =>
    iunfold isMaintCount at Hcnt
    icases Hcnt with ⟨%γ, #Hmu⟩
    wp_auto
    wp_apply wp_Lock γ _ (maintCountInv cnt) $$ [$Hsync $Hmu] as ⟨Hown, Hinv⟩
    iunfold maintCountInv at Hinv
    icases Hinv with ⟨%d, %h, %a, Hd, Hh, Ha⟩
    wp_auto
    wp_apply wp_Unlock γ _ (maintCountInv cnt) $$ [Hown Hd Hh Ha]
    · iframe Hmu Hown
      inext
      iapply maintCountInv_close cnt (d + W64 1) h a
      iframe Hd Hh Ha
    iapply HΦ; iexact Hlt

end Perennial.EtcdGrove.etcd_dist_client
