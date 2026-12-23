/-
**A stored role as its protobuf codec's objects** (#91 landing B2, 2026-12-23): what `proto.MarshalRole` and
`proto.UnmarshalRole` need between the auth store's predicates (`ownRole`, `ownRoleX`, `Buckets.lean`) and the codec's
(`EtcdPb.authRoleOwnP`, `EtcdPb.authRoleDecSt`, `authpb/PbRole.lean`):

- `ownRole_ownP`: an `ownRole` is an owned message holding `roleC` of its record, and that message back, at any size
  cache, is the `ownRole`;
- `authRoleDecSt_X`: the message decoded from the record's encoding is an `ownRoleX`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.Buckets
public import Proof.go_etcd_io.etcd.api.v3.authpb.PbRole

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

/-- A role's permissions number at most half the bytes of its encoding, and each key is two bytes shorter. -/
theorem permRepSize_two_mul (ks : List PermC) : 2 * ks.length ≤ permRepSize ks := by
  induction ks with
  | nil => simp [permRepSize]
  | cons k ks ih =>
    have := varintSize_pos1 (permSize k)
    simp only [permRepSize, List.map_cons, List.sum_cons, List.length_cons, permRecSize] at ih ⊢
    omega

theorem roleEncode_bounds (x : RoleRec) (h : (roleEncode x).length < 2 ^ 63) :
    x.perms.length < 2 ^ 62 ∧ ∀ w ∈ x.perms, w.key.length < 2 ^ 63 - 1 := by
  rw [roleEncode_length] at h
  simp only [authRoleSize, roleC] at h
  have h1 := permRepSize_two_mul (x.perms.map permCOf)
  rw [List.length_map] at h1
  refine ⟨by omega, fun w hw => ?_⟩
  have h2 := permRepSize_mem_le (x.perms.map permCOf) (permCOf w) (List.mem_map_of_mem hw)
  have h3 := permSize_key_le (permCOf w)
  simp only [permRecSize] at h2
  have h4 : (permCOf w).key = w.key := rfl
  rw [h4] at h3
  omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A stored role's permission is a frozen message holding its content. -/
theorem ownPermS_roC (p : Loc) (w : PermW) : ownPermS (GF := GF) p w ⊢ permRoC p (permCOf w) := by
  unfold ownPermS permRoC permCells permFields pbMsg permCOf
  iintro ⟨%Hp, %k, %re, #Ht, #Hk, #Hre, #Huf, ⟨%γ, #Hi⟩, #Hkb, #Hrb⟩
  isplitr
  · ipureintro; exact Hp.1
  isplitr
  · iexists k, re
    iframe Ht Hk Hre Hkb Hrb
  isplitr
  · isplitr
    · iexists γ; unfold pbCacheInv; iexact Hi
    isplitr
    · iexists slice.nil
      iframe Huf
      iapply ownSlice_nil
    ipureintro; exact ufWire_nil _
  ipureintro; exact ufWire_nil _

theorem ownPermsS_roC : ∀ (pl : List Loc) (ws : List PermW), pl.length = ws.length →
    ([∗list] x ∈ pl.zip ws, ownPermS (GF := GF) x.1 x.2) ⊢
      [∗list] p;k ∈ pl;ws.map permCOf, permRoC p k
  | [], [], _ => by
    simp only [List.map_nil]
    iintro -
    iapply BigSepL2.bigSepL2_nil.2
    iempintro
  | p :: pl, w :: ws, h => by
    have ih := ownPermsS_roC pl ws (by simpa using h)
    simp only [List.zip_cons_cons, List.map_cons]
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨H1, H2⟩
    iapply BigSepL2.bigSepL2_cons.2
    isplitl [H1]
    · iapply ownPermS_roC; iexact H1
    · iapply ih; iexact H2
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- **An owned role is an owned message holding its content**, and that message back, at any size cache, is
the owned role. -/
theorem ownRole_ownP (p : Loc) (x : RoleRec) :
    ownRole (GF := GF) p x ⊢ ∃ (sc : w32) (nm kp : GoSlice) (ps : List Loc),
      authRoleOwnP p (roleC x) sc nm kp slice.nil ps ∗
        ∀ sc' : w32, authRoleOwnP p (roleC x) sc' nm kp slice.nil ps -∗ ownRole p x := by
  unfold ownRole authRoleOwnP roleC
  iintro ⟨%st, %nm, %kp, %ps, %sc, Hp, #Hn, #Hkp, %Hlen, #Hps⟩
  iexists sc, nm, kp, ps
  isplitl [Hp]
  · iexists st
    iframe Hp Hn Hkp
    isplitr
    · iapply ownSlice_nil
    iapply (ownPermsS_roC ps x.perms Hlen); iexact Hps
  iintro %sc' ⟨%st', Hp, -⟩
  iexists st', nm, kp, ps, sc'
  iframe Hp Hn Hkp Hps
  ipureintro; exact Hlen

/-- A decoded permission with no unknown fields. -/
theorem permDecSt_X (E : CoPset) (p : Loc) (w : PermW) (hk : w.key.length < 2 ^ 63 - 1) :
    permDecSt (GF := GF) p (permCOf w) ⊢ |={E}=> ownPermX p w := by
  unfold permDecSt ownPermX permCOf
  iintro ⟨%v, Hp, Hk, Hre, %Hv, -, -⟩
  ihave ⟨Hp, %Hn⟩ := typedPointsto_not_null_dup _ _ _ $$ Hp
  rcases v with ⟨st, ty, k, re, uf, sc⟩
  obtain ⟨h1, h2⟩ := Hv
  replace h2 := h2 rfl
  simp only at h1 h2 ⊢
  subst h1 h2
  imod ownSlice_persist _ _ _ $$ Hk with #Hk
  imod ownSlice_persist _ _ _ $$ Hre with #Hre
  imodintro
  isplitr
  · ipureintro; exact ⟨Hn, hk⟩
  iexists st, k, re, sc
  iframe Hp Hk Hre

theorem permsDecSt_X (E : CoPset) : ∀ (pl : List Loc) (ws : List PermW),
    (∀ w ∈ ws, w.key.length < 2 ^ 63 - 1) →
    ([∗list] p;k ∈ pl;ws.map permCOf, permDecSt (GF := GF) p k) ⊢
      |={E}=> [∗list] x ∈ pl.zip ws, ownPermX x.1 x.2
  | [], ws, _ => by
    simp only [List.zip_nil_left]
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | p :: pl, [], _ => by
    simp only [List.zip_nil_right]
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | p :: pl, w :: ws, h => by
    have ih := permsDecSt_X E pl ws (fun w' hw => h w' (List.mem_cons_of_mem _ hw))
    simp only [List.zip_cons_cons, List.map_cons]
    iintro H
    icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨H1, H2⟩
    imod permDecSt_X E p w (h w (List.mem_cons_self ..)) $$ H1 with H1
    imod ih $$ H2 with H2
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe H1 H2

/-- **The message decoded from a role's encoding is that role, owned.** -/
theorem authRoleDecSt_X (E : CoPset) (p : Loc) (x : RoleRec) (h : (roleEncode x).length < 2 ^ 63) :
    authRoleDecSt (GF := GF) p (roleC x) ⊢ |={E}=> ownRoleX p x := by
  obtain ⟨hn, hk⟩ := roleEncode_bounds x h
  unfold authRoleDecSt ownRoleX roleC
  iintro ⟨%v, Hp, HN, ⟨%ps, Hps, Hcap, Hks⟩, %Hv, -, -⟩
  rcases v with ⟨st, nm, kp, uf, sc⟩
  replace Hv := Hv rfl
  simp only at Hv ⊢
  subst Hv
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  rw [List.length_map] at Hll
  imod ownSlice_persist _ _ _ $$ HN with #HN
  imod permsDecSt_X E ps x.perms hk $$ Hks with Hks
  imodintro
  iexists st, nm, kp, ps, sc
  iframe Hp HN Hps Hcap Hks
  ipureintro; exact ⟨Hll, hn⟩

end defs

end auth
end EtcdGrove
end Perennial
