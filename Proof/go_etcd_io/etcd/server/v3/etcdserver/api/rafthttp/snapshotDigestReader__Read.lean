/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/snapshotDigestReader__Read.lean`
(pr-nocrash/etcd-22953). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.snapshotDigestReader__Read
public import Spec.encoding.hex.EncodeToString

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api


section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]


set_option hygiene false in
/-- A `Read`'s return of the wrapped reader's `ys` with an error at a complete stream. -/
local macro "digest_ret" h:term : tactic => `(tactic| (
  iapply HΦ
  iexists ys, (xs.drop ys.length)
  iframe Hp HF
  isplitr
  · ipureintro
    refine ⟨by simp only [sint.nat, sint.Z] at Hn ⊢; omega, by simp, HPre', fun _ => $h⟩
  iunfold digestOwn
  iexists _, hi
  iframe Hd Hho HS
  dsimp only
  isplitr
  · rw [← Hri]; iexact Hrd'
  iframe #
  ipureintro
  exact ⟨Hh, HPre', fun _ _ => $h⟩))

set_option hygiene false in
/-- A `Read`'s return of the wrapped reader's `ys` and error, not `EOF`. -/
local macro "digest_notEOF" : tactic => `(tactic| (
  try wp_auto
  iapply HΦ
  iexists ys, (xs.drop ys.length)
  iframe Hp HF
  isplitr
  · ipureintro
    refine ⟨by simp only [sint.nat, sint.Z] at Hn ⊢; omega, by simp, HPre', HΦ'⟩
  iunfold digestOwn
  iexists _, hi
  iframe Hd Hho HS
  dsimp only
  isplitr
  · rw [← Hri]; iexact Hrd'
  iframe #
  ipureintro
  exact ⟨Hh, HPre', fun _ h => HΦ' h⟩))

set_option maxHeartbeats 4000000 in
theorem rafthttp.snapshotDigestReader.Read.wp_proof
    (hHex : hex.EncodeToString.spec (GF := GF) (hG := hG)) :
    rafthttp.snapshotDigestReader.Read.spec (GF := GF) (hG := hG) := by
  intro d Src F Pre Φs e r p xs
  wp_start as ⟨Hd, HF, Hp, #He⟩
  iunfold digestOwn at Hd
  icases Hd with ⟨%dv, %hi, Hd, #Hrd, %Hh, Hho, #Hhk, #Hfin, HS, %Hinv⟩
  obtain ⟨HPre, Hend⟩ := Hinv
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hhex : isPkgInit (PROP := IProp GF) pkg_id.encoding.hex $$ []
  · iPkgInit
  ihave HEOF := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at HEOF
  icases HEOF with ⟨%xe, #HEOF, -⟩
  iunfold http.ioEOF at He
  ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ He HEOF
  subst Heq
  try wp_auto
  rcases hen : dv.end' with ei | _
  · -- stopped: `0, r.end`
    try wp_auto
    iapply HΦ
    iexists [], xs
    simp only [List.append_nil, List.nil_append]
    iframe Hp HF
    isplitr
    · ipureintro
      refine ⟨by rfl, by simp, HPre, fun h => Hend (by rw [hen]; simp) (hen ▸ h)⟩
    iunfold digestOwn
    iexists dv, hi
    iframe Hd Hho HS
    iframe #
    ipureintro; exact ⟨Hh, HPre, Hend⟩
  · -- the wrapped reader's `Read`
    try wp_auto
    ihave #Hrd' := Hrd
    iunfold http.strongReaderOk at Hrd
    icases Hrd with ⟨%ri, %Hri, #HR⟩
    rw [Hri]
    ihave %Hlen0 := ownSlice_len _ _ _ $$ Hp
    try wp_auto
    wp_apply HR $$ [$HS $Hp] as %n %err ⟨%ys, %Hys, Hp, HS⟩
    · iunfold http.ioEOF; iexact He
    obtain ⟨Hn, HPre', HΦ', Hty⟩ := Hys
    ihave %Hlen := ownSlice_len _ _ _ $$ Hp
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hp
    have Hxl : (xs.length : Int) = sint.Z p.len := by
      have h1 := Hlen0.1; have h2 := Hlen0.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
    have Hyl : ys.length ≤ xs.length := by
      have h1 := Hlen.1; have h2 := Hlen0.1
      simp only [List.length_append, List.length_drop] at h1
      omega
    try wp_auto
    -- `r.hash.Write(p[:n])`
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z p.len := by
      refine ⟨by decide, ?_, ?_⟩
      · rw [Hn]; simp
      · rw [Hn]; omega
    rw [if_pos ⟨hb.1, hb.2.1, by have := Hwf.2; omega⟩]
    have hsl := ownSlice_slice (GF := GF) (V := w8) (W64 0) n p (DFrac.own 1) (ys ++ List.drop ys.length xs) hb
    icases hsl.1 $$ Hp with ⟨Hp0, Hpn, Hp1⟩
    try wp_auto
    rw [Hh]
    try wp_auto
    ihave #Hhk' := Hhk
    iunfold sha256.hashOk at Hhk
    icases Hhk with ⟨#HW, #HSum⟩
    ihave #HW' := HW $$ %(slice.slice p w8 (W64 0) n) %(DFrac.own 1)
    wp_apply HW' $$ [$Hho $Hpn] as %wn %werr ⟨Hho, Hpn⟩
    ihave Hp : p ↦* (ys ++ List.drop ys.length xs) $$ [Hp0 Hpn Hp1]
    · iapply hsl.2
      isplitl [Hp0]
      · iexact Hp0
      isplitl [Hpn]
      · rw [show sint.nat (W64 0) = 0 from rfl]; iexact Hpn
      iexact Hp1
    try wp_auto
    -- `if err == io.EOF`: `err` is well-typed, `EOF` a `*errorString`
    rcases err with ei | _
    · by_cases hty' : ei.ty = go.GoType.PointerType _root_.Perennial.errors.errorString.ty
      · obtain ⟨l, hl⟩ := Hty ei _ rfl hty'
        obtain ⟨ty, v⟩ := ei
        simp only at hty' hl
        subst hty' hl
        simp only [interface.mkOk]
        try wp_auto
        wp_if_destruct
        · -- at `EOF`: `finish(hex.EncodeToString(r.hash.Sum(nil)))`
          have HΦe : Φs (r ++ ys) := HΦ' (by rw [Hif])
          try wp_auto
          rw [Hh]
          try wp_auto
          wp_apply HSum $$ [$Hho] as %sl ⟨Hho, %bs, Hsl⟩
          wp_apply hHex sl (DFrac.own 1) bs $$ [$Hsl] as %s Hsl
          try wp_auto
          ihave #Hfin' := Hfin
          iunfold digestFinOk at Hfin'
          ihave #Hfs := Hfin' $$ %(r ++ ys) %s
          wp_apply Hfs $$ [$HS $HF] as %verr ⟨HS, HF⟩
          try wp_auto
          rcases verr with vi | _
          · try wp_auto
            digest_ret HΦe
          · try wp_auto
            digest_ret HΦe
        · digest_notEOF
      · simp only [interface.mkOk]
        try wp_auto
        try rw [if_neg hty']
        digest_notEOF
    · digest_notEOF
end proof

end EtcdGrove
end Perennial
