/- The writer's used map records request-ID prefixes for the entire run.
   The initial voters and every accepted addition stay in the history even
   after removal. An addition reaches Join only after the lookup succeeds
   with false and the writer has reserved the new prefix. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.initialIDLinked
public import Proof.google_golang_org.grpc.mem.SliceLoop

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter

open Iris Iris.BI Iris.ProofMode

abbrev usedPrefix (id : w64) : w64 := id &&& W64 65535

theorem usedPrefix_val (id : w64) : uint.Z (usedPrefix id) = uint.Z id % 2 ^ 16 := by
  have e : (W64 65535 : w64).toNat = 2 ^ 16 - 1 := by decide
  unfold usedPrefix uint.Z
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod]
  omega

def covers (mp : GMap w64 Bool) (ids : List w64) : Prop :=
  ∀ k, mp !! k = if k ∈ ids.map usedPrefix then some true else none

theorem covers_empty : covers ∅ [] := by
  intro k
  simp

theorem covers.insert {mp : GMap w64 Bool} {ids : List w64} (h : covers mp ids) (x : w64) :
    covers (<[usedPrefix x := true]> mp) (ids ++ [x]) := by
  intro k
  rw [List.map_append]
  by_cases hk : k = usedPrefix x
  · subst k; simp
  · rw [lookup_insert_ne mp true (Ne.symm hk), h k]; simp [hk]

/-- The deployment and request-ID allocator use arithmetic prefixes. -/
def prefixesOK (ids : List w64) : Prop :=
  (ids.map (fun x => uint.Z x % 2 ^ 16)).Nodup ∧
  ∀ x ∈ ids, uint.Z x % 2 ^ 16 ≠ 0

theorem prefixesOK.extend {ids : List w64} {x : w64} (h : prefixesOK ids)
    (hnz : usedPrefix x ≠ W64 0) (hf : usedPrefix x ∉ ids.map usedPrefix) :
    prefixesOK (ids ++ [x]) := by
  obtain ⟨hnd, hold⟩ := h
  constructor
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_singleton, List.mem_singleton] at hb
    rw [hb] at he
    rw [← usedPrefix_val, ← usedPrefix_val] at he
    exact hf (List.mem_map.mpr ⟨y, hy, by word⟩)
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · exact hold y h
    rw [List.mem_singleton] at h
    subst y
    rw [← usedPrefix_val]
    word

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]

def usedMap (l : Loc) (ids : List w64) : IProp GF :=
  iprop(∃ mp : GMap w64 Bool, l ↦$ mp ∗ ⌜covers mp ids⌝)

omit [GooseSemantics] [go.Semantics] in
theorem usedMap_empty (l : Loc) : (l ↦$ (∅ : GMap w64 Bool) : IProp GF) ⊢ usedMap l [] := by
  iintro H
  iunfold usedMap
  iexists ∅
  iframe
  ipureintro; exact covers_empty

theorem wp_used_insert (l : Loc) (ids : List w64) (x : w64) :
    {{ usedMap (GF := GF) l ids }}
      (App (App (App (Val (map.insert go.uint64)) (Val #l)) (Val #(usedPrefix x))) (Val #true))
    {{ RET #(); usedMap l (ids ++ [x]) }} := by
  iintro %Φ H HΦ
  iunfold usedMap at H
  icases H with ⟨%mp, Hmp, %h⟩
  wp_apply (wp_mapInsert go.uint64 l mp (usedPrefix x) true) $$ [$Hmp] as Hmp
  iapply HΦ
  iunfold usedMap
  iexists _
  iframe
  ipureintro; exact h.insert x

theorem wp_used_lookup (l : Loc) (ids : List w64) (x : w64) :
    {{ usedMap (GF := GF) l ids }}
      (App (App (Val (map.lookup1 go.uint64 go.bool)) (Val #l)) (Val #(usedPrefix x)))
    {{ RET #(decide (usedPrefix x ∈ ids.map usedPrefix)); usedMap l ids }} := by
  iintro %Φ H HΦ
  iunfold usedMap at H
  icases H with ⟨%mp, Hmp, %h⟩
  wp_apply (wp_map_lookup1 go.uint64 go.bool l mp (usedPrefix x)) $$ [$Hmp] as Hmp
  rw [h]
  have e : (if usedPrefix x ∈ ids.map usedPrefix then some true else none).getD
      (zero_val Bool) = decide (usedPrefix x ∈ ids.map usedPrefix) := by
    by_cases hmem : usedPrefix x ∈ ids.map usedPrefix
    · rw [ite_eq_left hmem, decide_eq_true hmem]; rfl
    · rw [ite_eq_right hmem, decide_eq_false hmem]; rfl
  rw [e]
  iapply HΦ
  iunfold usedMap
  iexists mp; iframe
  ipureintro; exact h

open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [memberchange.Assumptions]
variable [_root_.Perennial.sort.Assumptions] [_root_.Perennial.crypto.sha1.Assumptions]
variable [encoding.binary.Assumptions]

/-- The range closure from memberchange.Run with the three captured cells
    substituted. The writer sets used[initialID(d, m) & 0xffff] = true. -/
abbrev seedFn (dp usedp mp : Loc) : GoFunc :=
  ⟨BAnon, "$key", Lam "$value"
    (App (App (Val exceptionSeq) (Lam BAnon
      (App (App (Val exceptionSeq) (Lam BAnon
        (Let "$r0" (Val #true)
          (App (Val doExecute)
            (App (App (App (Val (map.insert go.uint64))
              (App (Val (GoInstruction (GoLoad (go.GoType.MapType go.uint64 go.bool)))) (Val #usedp)))
              (App (Val (GoInstruction (GoOp GoAnd go.uint64)))
                (Pair
                  (Let "$a0" (App (Val (GoInstruction (GoLoad deployment.Deployment.ty))) (Val #dp))
                    (Let "$a1" (App (Val (GoInstruction (GoLoad deployment.Member.ty))) (Val #mp))
                      (App (App (App (Val (GoInstruction (FuncResolve memberchange.initialID [])))
                        (Val #())) (Var "$a0")) (Var "$a1")))) (Val #(W64 65535))))) (Var "$r0"))))))
        (App (Val doExecute) (Var "$key")))))
      (App (Val doExecute)
        (App (Val (GoInstruction (GoStore deployment.Member.ty))) (Pair (Val #mp) (Var "$value")))))⟩

attribute [-instance] pure_wp_slice_for_range

set_option maxHeartbeats 1200000 in
theorem wp_seed (dp usedp mp l : Loc) (a : deployment.Member)
    (v : deployment.Deployment) (d : Deployment)
    (Φ : val → IProp GF) (hfips : crypto.fips140.GodebugFips140Off)
    (hp : ∀ m ∈ d.members, Net.addrOk m.peer = true ∧ m.peer.length ≤ typed.maxLen) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       deploymentRepr v d ∗ dp ↦ v ∗ usedp ↦ l ∗ mp ↦ a ∗ usedMap l [] -∗
    (dp ↦ v ∗ usedp ↦ l ∗ usedMap l d.ids -∗ Φ executeVal) -∗
    WP
      (App (App (Val (slice.forRange deployment.Member.ty)) (Val #v.Members'))
        (Val #(seedFn dp usedp mp)))
    {{ Φ }} := by
  iintro ⟨#Hpkg, #Hd, Hdptr, Hused, Hm, Hmap⟩ HΦ
  iunfold deploymentRepr at Hd
  icases Hd with ⟨#Hms, %htok, -⟩

  wp_apply (grpc.mem.wp_slice_range_ro (V := deployment.Member) _ v.Members'
    (d.members.map Member.val) DFrac.discard (seedFn dp usedp mp)
    (fun i => iprop(∃ b : deployment.Member,
      dp ↦ v ∗ usedp ↦ l ∗ mp ↦ b ∗ usedMap l (d.ids.take i)))) $$ Hms [Hdptr Hused Hm Hmap]
  · iexists a; iframe
  · imodintro
    iintro %i %x %hx ⟨%b, Hdptr, Hused, Hm, Hmap⟩ Hps
    rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨ha, hb⟩ := hp k (List.mem_of_getElem? hk)
    unfold seedFn
    wp_auto
    wp_apply (initialID.wp_proof v k hfips ha hb) $$ []
    (try wp_auto)
    rw [htok]
    wp_apply (wp_used_insert l (d.ids.take i) (memberId (go!"http://" ++ k.peer) d.token))
      $$ [$Hmap] as Hmap
    (try wp_auto)
    have hi : d.ids[i]? = some (memberId (go!"http://" ++ k.peer) d.token) := by
      rw [Deployment.ids, List.getElem?_map, hk]; rfl
    rw [List.take_add_one, hi, Option.toList_some]
    isplitl []
    · itrivial
    isplitl [Hdptr Hused Hm Hmap]
    · iexists _; iframe
    iexact Hps
  · iintro ⟨%b, Hdptr, Hused, -, Hmap⟩ -
    rw [show (d.members.map Member.val).length = d.ids.length by simp [Deployment.ids],
        List.take_length]
    iapply HΦ; iframe

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
end
