/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__String.lean`
(`server/etcdserver/api/membership/cluster.go:213`; 2026-12-28, until then a trust-boundary axiom). Lean-first.

Under the cluster's lock, the lock invariant's half of the members map and the caller's (`clusterMem`) make the whole
map (`memAt_join`), as in `RaftCluster__MemberIDsMem.lean`; `Sprintf("%+v", m)` prints each member from its record
(`memberAt_rec`, `holds_member`), each text shorter than `maxAddr`, so that `strings.Join` of at most `2^13` of them
does not panic. The removed map is empty (`rcLockInv`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__String
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberRec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberTree
public import Proof.fmt.FprintfBuilder
public import Perennial.Proof.strings.Results

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.fmt (NoMethodType SwitchType)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

local notation "idTy" => _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.ID.ty
local notation "memTy" => _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty

/-- The arguments of `"{ClusterID:%s "`: an id, printed by its `String()`. -/
private theorem cid_argsOk (hID : types.ID.String.spec (GF := GF) (hG := hG)) (cid : w64) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ⊢
      _root_.Perennial.fmt.argsOk _root_.Perennial.fmt.methodVerbs go!"{ClusterID:%s "
        [interface.mkOk idTy #cid] := by
  iintro #Hpkg
  iapply _root_.Perennial.fmt.argsOk_intro (ds := [⟨W8 115, false⟩]) (by rfl)
  unfold _root_.Perennial.fmt.argsOkAt
  isplitl
  · unfold _root_.Perennial.fmt.argOkAt
    iright; iright; ileft
    isplitr
    · ipureintro; exact ⟨by decide, rfl, fun h => absurd h (by decide)⟩
    unfold _root_.Perennial.fmt.argOk
    iright; iright
    isplitr
    · rw [_root_.Perennial.fmt.stringMethodSpec_unfold]
      iintro !> %Φ HΦ
      wp_apply hID cid as %s -
      iapply HΦ
    · ipureintro
      have h1 := (go.MethodSetIs.method_set_is (t := idTy) go!"Format")
      have h2 := (go.MethodSetIs.method_set_is (t := idTy) go!"Error")
      have h3 := (go.MethodSetIs.method_set_is (t := idTy) go!"String")
      have h4 := (go.MethodSetIs.method_set_is (t := idTy) go!"CanInterface")
      simp (config := { decide := true }) only [go.methodSetLookup, reduceIte] at h1 h2 h3 h4
      exact ⟨by simpa using h1, by simpa using h2,
        by simpa [_root_.Perennial.fmt.noArgStringSig] using h3, by simpa using h4⟩
  · unfold _root_.Perennial.fmt.argsOkAt; itrivial

/-- The argument of the two other formats: a string. -/
private theorem str_argsOk (format s : GoString) :
    ⊢ _root_.Perennial.fmt.argsOk (GF := GF) _root_.Perennial.fmt.methodVerbs format
        [interface.mkOk go.string #s] :=
  _root_.Perennial.fmt.argsOk_of_argsWf (_root_.Perennial.fmt.ArgsWf.cons_string s _ .nil)

private theorem member_noMethod : NoMethodType (go.PointerType memTy) := by
  refine ⟨?_, rfl, by go_type_set, by go_type_set, by go_type_set⟩
  unfold SwitchType _root_.Perennial.reflect.Value.ty
  simp [go.bool, go.float32, go.float64, go.complex64, go.complex128, go.int, go.int8, go.int16,
    go.int32, go.int64, go.uint, go.uint8, go.uint16, go.uint32, go.uint64, go.uintptr, go.string]

set_option maxHeartbeats 1600000 in
theorem membership.RaftCluster.String.wp_proof [HasExt reflectExt]
    (hID : types.ID.String.spec (GF := GF) (hG := hG)) (hSprintf : fmt.SprintfLen.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.String.spec (GF := GF) (hG := hG) := by
  intro c cid mem
  wp_start as ⟨#Hrc, #Hcid, Hcm, %Hsize⟩
  iunfold membership.isRaftCluster at Hrc
  iunfold membership.isRaftClusterU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  iunfold membership.isRaftClusterV at Hrc
  iunfold membership.clusterCid at Hcid
  iunfold membership.clusterMem at Hcm
  icases Hcm with ⟨%mps, Hcm⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hstrings : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%ms', %mem', Hmem, %Hsz, %Hvot, Hloc, %rp, Hrm, Hrmap, Hslots⟩
  icases membership.memAt_join c ms' mps mem' mem $$ [Hmem Hcm] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨h1, h2⟩ := Hag
  subst ms' mem'
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  (try wp_auto)
  ihave Hb := strings.ownBuilder_zero _ $$ «$r0»
  wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk idTy #cid])
  isplitr
  · ipureintro; rfl
  iintro %sa ⟨Hsa, -⟩
  (try wp_auto)
  wp_apply (fmt.wp_Fprintf_builder _ _ _ _ _ _) $$ [Hsa Hb] as %n1 %e1 ⟨-, %s1, Hb⟩
  · iframe Hsa Hb
    iframe #
    iapply cid_argsOk hID cid $$ Htypes
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (keys : List w64) (i : Int) => iprop(
      ∃ (sl' : GoSlice) (xs : List GoString) (x : Loc),
      "%Hi" ∷ ⌜0 ≤ i ∧ xs.length = i.toNat ∧ ∀ y ∈ xs, y.length ≤ 2 ^ 47⌝ ∗
      "ms" ∷ ms_ptr ↦ sl' ∗
      "Hsl" ∷ sl' ↦* xs ∗
      "Hcap" ∷ ownSliceCap GoString sl' (DFrac.own 1) ∗
      "Hmems" ∷ ([∗map] k ↦ m ∈ mps, membership.memberAt m 1 ((mem !! k).getD default)) ∗
      "m" ∷ m_ptr ↦ x)) $$ Hmap
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [ms m Hmems]
  · iexists slice.nil, [], zero_val Loc
    simp only [named]
    iframe ms m Hmems
    isplitl []
    · ipureintro; exact ⟨by omega, rfl, by simp⟩
    isplitl []
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  isplitr
  · imodintro
    iintro %i %key %vv ⟨%Hkey, %Hvv⟩ HP
    iNamed HP
    (try wp_auto)
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
        ((mem !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    icases membership.memberAt_rec _ _ $$ Hown with ⟨%pu, %cu, Hm, Hpus, #Hcus, -, Hback⟩
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hm
    obtain ⟨t, R, hat, hR, ht⟩ := membership.holds_member (GF := GF) vv Hnn (DFrac.own 1) (DFrac.own 1)
      DFrac.discard ((mem !! key).getD default).id pu cu ((mem !! key).getD default).isLearner
      ((mem !! key).getD default).name ((mem !! key).getD default).peerURLs
      ((mem !! key).getD default).clientURLs
    wp_apply (wp_slice_literal (V := GoInterface) [interface.mkOk (go.PointerType memTy) #vv])
    isplitr
    · ipureintro; rfl
    iintro %sb ⟨Hsb, -⟩
    (try wp_auto)
    wp_apply (_root_.Perennial.fmt.wp_Sprintf_plusv_len hSprintf (T := go.PointerType memTy) ⟨Loc, vv⟩ t R _
      (DFrac.own 1) (member_noMethod (GF := GF)) (by rw [go.is_underlying (t := go.PointerType memTy)]; rfl) hat ht)
      $$ [Hsb Hm Hpus] as %txt ⟨%Htxt, -, HR⟩
    · iframe Hsb
      iframe #
      iapply hR.2
      iframe Hm Hpus Hcus
      iapply membership.id_methodSpec hID $$ Htypes
    icases hR.1 $$ HR with ⟨Hm, -, Hpus, -⟩
    ihave Hown := Hback $$ Hm Hpus
    ihave Hmems := Hmclose $$ Hown
    (try wp_auto)
    wp_apply (wp_slice_literal (V := GoString) [txt])
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    (try wp_auto)
    wp_apply wp_slice_append (V := GoString) _ _ _ _ _ $$ [$Hsl $Hcap $Hsl2] as %sl3 ⟨Hsl, Hcap, -⟩
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists sl3, (xs ++ [txt]), vv
    simp only [named]
    iframe ms Hsl Hcap Hmems m
    ipureintro
    refine ⟨by omega, by rw [List.length_append, Hi.2.1]; simp only [List.length_cons, List.length_nil]; omega, ?_⟩
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact Hi.2.2 y hy
    · rw [List.mem_singleton.1 hy]; simp only [maxAddr] at Htxt; omega
  iintro HP Hmap
  iNamed HP
  (try wp_auto)
  wp_apply (_root_.Perennial.strings.Join_bounded_of _root_.Perennial.strings.wp_Join sl' xs (DFrac.own 1)
    go!" " (2 ^ 47) Hi.2.2 (by
      have h := Hi.2.1
      have h' := Hdom.2
      unfold _root_.Perennial.strings.joinMax
      simp only [List.length_cons, List.length_nil]
      have : xs.length ≤ 2 ^ 13 := by omega
      calc xs.length * (2 ^ 47 + (0 + 1)) ≤ 2 ^ 13 * (2 ^ 47 + (0 + 1)) := Nat.mul_le_mul_right _ this
        _ < 2 ^ 61 := by decide)) $$ [$Hsl] as Hsl
  wp_apply (wp_slice_literal (V := GoInterface)
    [interface.mkOk go.string #((go!" " : GoString).intercalate xs)])
  isplitr
  · ipureintro; rfl
  iintro %sd ⟨Hsd, -⟩
  (try wp_auto)
  wp_apply (fmt.wp_Fprintf_builder _ _ _ _ _ _) $$ [Hsd Hb] as %n2 %e2 ⟨-, %s2, Hb⟩
  · iframe Hsd Hb
    iframe #
    iapply str_argsOk
  (try wp_auto)
  -- the removed ids: none
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Bool) (fun (_ : List w64) (_ : Int) => iprop(
      "ids" ∷ ids_ptr ↦ slice.nil)) $$ Hrmap
  iintro %keys' -
  isplitl [ids]
  · iexact ids
  isplitr
  · imodintro
    iintro %i %key %vv ⟨-, %Hvv⟩ -
    rw [GMap.lookup_empty] at Hvv
    cases Hvv
  iintro ids Hrmap
  iunfold named at ids
  (try wp_auto)
  ihave Hnil := ownSlice_nil (V := GoString) (DFrac.own 1)
  wp_apply (_root_.Perennial.strings.Join_bounded_of _root_.Perennial.strings.wp_Join slice.nil []
    (DFrac.own 1) go!" " 0 (by simp) (by unfold _root_.Perennial.strings.joinMax; simp)) $$ [$Hnil] as -
  wp_apply (wp_slice_literal (V := GoInterface)
    [interface.mkOk go.string #((go!" " : GoString).intercalate [])])
  isplitr
  · ipureintro; rfl
  iintro %se ⟨Hse, -⟩
  (try wp_auto)
  wp_apply (fmt.wp_Fprintf_builder _ _ _ _ _ _) $$ [Hse Hb] as %n3 %e3 ⟨-, %s3, Hb⟩
  · iframe Hse Hb
    iframe #
    iapply str_argsOk
  (try wp_auto)
  wp_apply (strings.Builder.wp_String _ _) $$ Hb as Hb
  ihave Hmem : membership.memAt (GF := GF) c 1 mps mem $$ [Hfl Hmap Hmems]
  · iunfold membership.memAt
    iexists mp
    iframe
    ipureintro; exact Hdom
  icases membership.memAt_halve c mps mem $$ Hmem with ⟨Hmem, Hcm⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hloc Hrm Hrmap Hslots]
  · inext
    iunfold membership.rcLockInv
    iexists mps, mem
    iframe Hmem Hloc
    isplitr
    · ipureintro; exact Hsz
    isplitr
    · ipureintro; exact Hvot
    iexists rp
    iframe
  (try wp_auto)
  iapply HΦ
  iunfold membership.clusterMem
  iexists mps
  iexact Hcm

end proof

end EtcdGrove
end Perennial
