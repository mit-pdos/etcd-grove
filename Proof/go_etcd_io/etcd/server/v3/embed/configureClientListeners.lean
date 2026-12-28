/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/configureClientListeners.lean`. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.configureClientListeners
public import Spec.go_etcd_io.etcd.server.v3.embed.newServeCtx
public import Spec.go_etcd_io.etcd.server.v3.embed.resolveURL
public import Spec.go_etcd_io.etcd.server.v3.embed.updateCipherSuites
public import Spec.go_etcd_io.etcd.server.v3.embed.updateMinMaxVersions
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.LimitListener
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewListenerWithOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithSkipTLSInfoCheck
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.WithSocketOpts
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo__Empty
public import Spec.net.url.URL__String
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Fatal
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Uint64
public import Spec.go_uber_org.zap.Int
public import Proof.go_etcd_io.etcd.server.v3.embed.StartDeferLaw
public import Proof.net.ListenerOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

private theorem lookup_singleton_isSome'' (k x : GoString) (v : Loc) :
    (({[k := v]} : GMap GoString Loc) !! x).isSome ↔ x = k := by
  by_cases h : k = x
  · subst h; simp
  · have h' : ¬ x = k := fun e => h e.symm
    simp [h, h']

/-- `for range` over a map of one key: its body once, which goes on after the loop, or returns. -/
private theorem range_one (body : GoFunc) (mref v : Loc) (k : GoString) (dq : DFrac) (Φ : val → IProp GF) :
    mref ↦${dq} ({[k := v]} : GMap GoString Loc) ∗
      WP (App (App (Val #body) (Val #k)) (Val #v)) {{ w, (⌜w = executeVal⌝ ∗ (mref ↦${dq} ({[k := v]} : GMap GoString Loc) -∗ Φ executeVal)) ∨
        (∃ r, ⌜w = returnVal r⌝ ∗ (mref ↦${dq} ({[k := v]} : GMap GoString Loc) -∗ Φ w)) }} ⊢
      WP (App (App (Val (map.forRange go.string (go.GoType.PointerType serveCtx.ty))) (Val #mref)) (Val #body)) {{ Φ }} := by
  iintro ⟨Hm, HW⟩
  iapply wp_map_for_range (K := GoString) (V := Loc) (fun _ (i : Int) => if i = 0 then
    WP (App (App (Val #body) (Val #k)) (Val #v)) {{ w, (⌜w = executeVal⌝ ∗ (mref ↦${dq} ({[k := v]} : GMap GoString Loc) -∗ Φ executeVal)) ∨
        (∃ r, ⌜w = returnVal r⌝ ∗ (mref ↦${dq} ({[k := v]} : GMap GoString Loc) -∗ Φ w)) }}
    else iprop(⌜0 < i⌝ ∗ (mref ↦${dq} ({[k := v]} : GMap GoString Loc) -∗ Φ executeVal))) _ _ _ mref _ dq $$ Hm
  iintro %keys ⟨%Hmem, %Hlen, %Hnd⟩
  have h1 : keys = [k] := by
    have hm : ∀ x, x ∈ keys ↔ x = k := by
      intro x; rw [Hmem x, lookup_singleton_isSome'']
    match keys, Hnd, hm with
    | [], _, hm => exact absurd ((hm k).2 rfl) (by simp)
    | [a], _, hm => rw [(hm a).1 (by simp)]
    | a :: b :: l, hnd, hm =>
      have ha := (hm a).1 (by simp); have hb := (hm b).1 (by simp)
      subst ha; subst hb; simp at hnd
  subst h1
  rw [← Hlen]
  isplitl [HW]
  · simp only [↓reduceIte]; iexact HW
  isplitr
  · imodintro
    iintro %i %key %w ⟨%Hk, %Hw⟩ HP
    have hi : i.toNat = 0 := by have := (List.getElem?_eq_some_iff.1 Hk).1; simpa using this
    rw [hi] at Hk
    obtain rfl : k = key := by simpa using Hk
    obtain rfl : v = w := by simpa [GMap.lookup_singleton] using Hw
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_left rfl]
      iapply wp_wand $$ HP
      iintro %w HQ
      unfold forMapPostcondition
      icases HQ with (⟨%hw, HQ⟩ | ⟨%r, %hw, HQ⟩)
      · iright; ileft
        isplitr
        · ipureintro; exact hw
        rw [ite_eq_right (by decide)]
        iframe HQ
        ipureintro; decide
      · iright; iright; iright; ileft
        iexists r
        iframe HQ
        ipureintro; exact hw
    · rw [ite_eq_right h0]
      icases HP with ⟨%hp, -⟩
      exfalso; omega
  rw [ite_eq_right (by simp)]
  iintro ⟨-, HQ⟩ Hm
  iapply HQ $$ Hm

/-- The serving context of the URL `u`, before it listens. -/
private def ctxFor (lg : Loc) (ctx : GoInterface) (cancel : GoFunc) (mh : Loc) (ch : GoChan) (u : _root_.Perennial.net.url.URL)
    (l : GoInterface) : serveCtx :=
  { lg' := lg, l' := l, scheme' := u.Scheme', addr' := u.Host', network' := go!"tcp", secure' := false, insecure' := true,
    httpOnly' := false, ctx' := ctx, cancel' := cancel, userHandlers' := mh, serviceRegister' := func.nil, serversC' := ch,
    closeOnce' := zeroValDef, wg' := zeroValDef }

/-- The serving context at the end of the second loop. -/
private def sctxMade (lg : Loc) (u : _root_.Perennial.net.url.URL) (sc : Loc) : IProp GF :=
  iprop(∃ (ctx : GoInterfaceOk) (γx : context.ContextNames) (cancel : GoFunc) (mh : Loc) (ch : GoChan) (γ : ChanNames),
    sc ↦ ctxFor lg (GoInterface.ok ctx) cancel mh ch u GoInterface.nil ∗
    context.isContext ctx { Values := ∅, Deadline := none, Done_gn := γx, PDone := iprop(True) } ∗ embed.cancelOk cancel ∗
    mh ↦$ (∅ : GMap GoString GoInterface) ∗ isChan ch γ Loc ∗ ⌜γ.chanCap = W64 2⌝ ∗ ownChan γ Loc (.Buffered []))

/-- `append(s, t...)` of an empty `t`: `s` itself, which need not be owned. -/
private theorem wp_append_empty (sl sl2 : GoSlice) (us : List _root_.Perennial.net.url.URL) (h : sl2.len = W64 0) (Φ : val → IProp GF) :
    sl ↦*□ us ∗ (∀ s' : GoSlice, s' ↦*□ us -∗ Φ #s') ⊢
      WP (App (App (Val #(functions go.append [go.GoType.SliceType _root_.Perennial.net.url.URL.ty])) (Val #sl)) (Val #sl2)) {{ Φ }} := by
  iintro ⟨#Hs, HΦ⟩
  ihave %hlen := ownSlice_len _ _ _ $$ Hs
  ihave %hwf := ownSlice_wf _ _ _ $$ Hs
  iapply wp_slice_append_fits (V := _root_.Perennial.net.url.URL) sl sl2 Φ ?_ ?_
  · rw [h]; exact ⟨by word, by decide⟩
  · rw [h, show sint.Z (W64 0) = 0 by decide]; word
  iapply wp_slice_copy_of_len_zero _ _ h $$ []
  · itrivial
  inext
  iintro -
  isplitr
  · ipureintro; exact isPanic_intoVal _
  imodintro
  iapply HΦ
  rw [h, show sl.len + W64 0 = sl.len by word]
  icases (ownSlice_slice (W64 0) sl.len sl DFrac.discard _ ⟨by decide, by rw [show sint.Z (W64 0) = 0 by decide]; word, Int.le_refl _⟩).1 $$ Hs with ⟨-, #H, -⟩
  rw [show subslice (sint.nat (W64 0)) (sint.nat sl.len) us = us by
    rw [← hlen.1, show sint.nat (W64 0) = 0 by decide]; simp [subslice]]
  iexact H

theorem embed.configureClientListeners.wp_proof
    (wp_SelfCert : embed.Config.ClientSelfCert.law (GF := GF) (hG := hG))
    (wp_FDLimit : runtime.FDLimit.lawBound (GF := GF) (hG := hG))
    (wp_updateCipherSuites : embed.updateCipherSuites.spec (GF := GF) (hG := hG))
    (wp_updateVersions : embed.updateMinMaxVersions.spec (GF := GF) (hG := hG))
    (wp_resolveURL : embed.resolveURL.spec (GF := GF) (hG := hG))
    (wp_newServeCtx : embed.newServeCtx.spec (GF := GF) (hG := hG))
    (wp_Empty : transport.TLSInfo.Empty.spec (GF := GF) (hG := hG))
    (wp_NewListener : transport.NewListenerWithOpts.spec (GF := GF) (hG := hG))
    (wp_WithSocketOpts : transport.WithSocketOpts.spec (GF := GF) (hG := hG))
    (wp_WithSkip : transport.WithSkipTLSInfoCheck.spec (GF := GF) (hG := hG))
    (wp_LimitListener : transport.LimitListener.spec (GF := GF) (hG := hG))
    (wp_Warn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (wp_Fatal : zap.Logger.Fatal.spec (GF := GF) (hG := hG))
    (wp_URLString : http.URLStringPlain_spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Uint64 : zap.Uint64.spec (GF := GF) (hG := hG))
    (wp_Int : zap.Int'.spec (GF := GF) (hG := hG)) :
    embed.configureClientListeners.spec (GF := GF) (hG := hG) := by
  intro la P Q p c vn vx u hvn hvx hpl hu
  wp_start as ⟨Hc, #Hlg, #Hus, ⟨%hla, Hap⟩⟩
  subst hla
  wp_auto
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  have acc : ∀ t' : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo, (p ↦ c : IProp GF) ⊢
      structFieldRef Config go!"ClientTLSInfo" p ↦ c.ClientTLSInfo' ∗
        (structFieldRef Config go!"ClientTLSInfo" p ↦ t' -∗ p ↦ { c with ClientTLSInfo' := t' }) := fun t' => Access.access
  have acc0 : (p ↦ c : IProp GF) ⊢ structFieldRef Config go!"ClientTLSInfo" p ↦ c.ClientTLSInfo' ∗
      (structFieldRef Config go!"ClientTLSInfo" p ↦ c.ClientTLSInfo' -∗ p ↦ c) := acc c.ClientTLSInfo'
  have acc1 : (p ↦ c : IProp GF) ⊢ structFieldRef Config go!"ClientTLSInfo" p ↦ c.ClientTLSInfo' ∗
      (structFieldRef Config go!"ClientTLSInfo" p ↦ { c.ClientTLSInfo' with MinVersion' := vn, MaxVersion' := vx } -∗
        p ↦ embed.clientVersions c vn vx) := acc _
  icases acc0 $$ Hc with ⟨Ht, Hback⟩
  wp_apply wp_updateCipherSuites _ _ _ hpl.noCiphers $$ [Ht] as Ht
  · iexact Ht
  ihave Hc := Hback $$ Ht
  try wp_auto
  wp_apply wp_SelfCert p _ hpl.noAutoTLS $$ [Hc] as Hc
  · iexact Hc
  try wp_auto
  icases acc1 $$ Hc with ⟨Ht, Hback⟩
  wp_apply wp_updateVersions _ _ _ _ vn vx hvn hvx $$ [Ht] as Ht
  · iframe Ht
  ihave Hc := Hback $$ Ht
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = embed.clientVersions c vn vx := ⟨_, rfl⟩
  have h1 : c1.EnablePprof' = false := by rw [hc1]; exact hpl.noDebug.1
  have h2 : c1.ListenClientHttpUrls'.len = W64 0 := by rw [hc1]; exact hpl.noHttpOnly
  have h3 : c1.ListenClientUrls' = c.ListenClientUrls' := by rw [hc1]; rfl
  have h4 : c1.logger' = c.logger' := by rw [hc1]; rfl
  have h5 : c1.UserHandlers' = map.nil := by rw [hc1]; exact hpl.noHandlers.1
  have h6 : c1.ServiceRegister' = zeroValDef := by rw [hc1]; exact hpl.noHandlers.2
  have h7 : c1.LogLevel' ≠ go!"debug" := by rw [hc1]; exact hpl.noDebug.2
  have h8 : c1.SocketOpts'.ReusePort' = false ∧ c1.SocketOpts'.ReuseAddress' = false := by rw [hc1]; exact hpl.noSocketOpts
  rw [← hc1, ← h3, ← h4]
  clear hc1
  try wp_auto
  rw [h1]
  try wp_auto
  wp_apply wp_map_make1 (K := GoString) (V := Loc) as %sm Hsm
  try wp_auto
  wp_bind (App (App (Val #(functions go.append _)) _) _)
  iapply wp_append_empty _ _ _ h2
  iframe Hus
  iintro %all #Hall
  try wp_auto
  ihave %hall := ownSlice_len _ _ _ $$ Hall
  have hall1 : sint.Z all.len = 1 := by have h1 := hall.1; have h2 := hall.2; simp only [List.length_singleton] at h1; word
  -- the first loop: warnings only
  ihave HF : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "Hc" ∷ p ↦ c1 ∗ "cfg" ∷ cfg_ptr ↦ p ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 1⌝ : IProp GF) $$ [i Hc cfg]
  · iexists W64 0; iframe; ipureintro; decide
  wp_for HF
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · obtain rfl : k = W64 0 := by word
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z all.len from ⟨by decide, Hif⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index all (sint.Z (W64 0)) [u] _ u (by decide)) $$ [] as -
    · iframe Hall; ipureintro; rfl
    rw [decide_eq_true hu.1.1]
    wp_auto
    wp_apply wp_Empty as %b -
    -- the two warnings, or neither
    have hs1 : ¬ u.Scheme' = go!"https" := by rw [hu.1.1]; decide
    have hs2 : ¬ u.Scheme' = go!"unixs" := by rw [hu.1.1]; decide
    wp_bind (If _ _ _)
    iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ p ↦ c1 ∗ cfg_ptr ↦ p ∗ u_ptr ↦ u)) $$ [Hc cfg u]
    · cases b
      all_goals wp_auto
      · wp_apply (wp_URLString _ _ _ hu.1) $$ [u] as u
        · first | iexact u | (iframe; iPkgInit)
        wp_apply wp_String as %f -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨-, -⟩
        wp_auto
        wp_apply wp_Warn $$ []
        · iframe Hlg
        iframe; ipureintro; rfl
      · iframe; ipureintro; rfl
    iintro %w ⟨%hw, Hc, cfg, u⟩
    subst hw
    wp_auto
    wp_bind (If _ _ _)
    iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ p ↦ c1 ∗ cfg_ptr ↦ p ∗ u_ptr ↦ u)) $$ [Hc cfg u]
    · rcases hca : c1.ClientTLSInfo'.ClientCertAuth' with _ | _
      · wp_auto
        iframe; ipureintro; rfl
      · wp_auto
        wp_apply (wp_URLString _ _ _ hu.1) $$ [u] as u
        · first | iexact u | (iframe; iPkgInit)
        wp_apply wp_String as %f -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl ⟨-, -⟩
        wp_auto
        wp_apply wp_Warn $$ []
        · iframe Hlg
        iframe; ipureintro; rfl
    iintro %w ⟨%hw, Hc, cfg, u⟩
    subst hw
    wp_auto
    rw [decide_eq_false hs1]
    wp_auto
    rw [decide_eq_false hs2]
    wp_auto
    wp_for_post
    iframe
    iexists W64 0 + W64 1
    iframe
    ipureintro; decide
  -- the second loop: the serving context
  clear Hk Hif
  have hs1 : ¬ u.Scheme' = go!"https" := by rw [hu.1.1]; decide
  have hs2 : ¬ u.Scheme' = go!"unixs" := by rw [hu.1.1]; decide
  have hs3 : ¬ u.Scheme' = go!"unix" := by rw [hu.1.1]; decide
  ihave %hul := ownSlice_len _ _ _ $$ Hus
  have hul1 : sint.Z c1.ListenClientUrls'.len = 1 := by
    have h1 := hul.1; have h2 := hul.2; simp only [List.length_singleton] at h1; word
  ihave HF : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "Hc" ∷ p ↦ c1 ∗ "cfg" ∷ cfg_ptr ↦ p ∗ "u" ∷ (∃ w : _root_.Perennial.net.url.URL, u_ptr ↦ w) ∗
      "Hm" ∷ ((⌜k = W64 0⌝ ∗ sm ↦$ (∅ : GMap GoString Loc)) ∨
        (⌜k = W64 1⌝ ∗ ∃ sc : Loc, sm ↦$ ({[u.Host' := sc]} : GMap GoString Loc) ∗ sctxMade c1.logger' u sc)) : IProp GF) $$ [i Hc cfg u Hsm]
  · iexists W64 0; iframe i Hc cfg
    isplitl [u]
    · iexists _; iexact u
    ileft; iframe; ipureintro; rfl
  wp_for HF
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  icases Hm with (⟨%hk, Hm⟩ | ⟨%hk, Hm⟩)
  · subst hk
    rw [decide_eq_true (show sint.Z (W64 0) < sint.Z c1.ListenClientUrls'.len by rw [hul1]; decide)]
    simp only [↓reduceIte]
    icases u with ⟨%w0, u⟩
    wp_auto
    simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z c1.ListenClientUrls'.len from ⟨by decide, by rw [hul1]; decide⟩, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index c1.ListenClientUrls' (sint.Z (W64 0)) [u] _ u (by decide)) $$ [] as -
    · iframe Hus; ipureintro; rfl
    wp_apply wp_resolveURL
    rw [ite_eq_right (show ¬ (u.Scheme' = go!"unix" ∨ u.Scheme' = go!"unixs") from fun h => h.elim hs3 hs2),
      ite_eq_right (show ¬ (u.Scheme' = go!"unix" ∨ u.Scheme' = go!"unixs") from fun h => h.elim hs3 hs2),
      decide_eq_false (show ¬ (u.Scheme' = go!"https" ∨ u.Scheme' = go!"unixs") from fun h => h.elim hs1 hs2)]
    wp_apply (wp_map_lookup1 go.string (go.GoType.PointerType serveCtx.ty) sm (∅ : GMap GoString Loc) u.Host') $$ Hm as Hm
    wp_apply wp_newServeCtx $$ [] as %sc %ctx %γx %cancel %mh %ch %γ ⟨Hsc, #Hctx, #Hcancel, Hmh, #Hch, %hcap, Hown⟩
    · iframe Hlg; try iPkgInit
    wp_apply (wp_mapInsert (K := GoString) (V := Loc) go.string sm (∅ : GMap GoString Loc) u.Host' sc) $$ Hm as Hm
    iunfold embed.newCtxOf at Hsc
    try wp_auto
    wp_for_post
    iframe HΦ Hap defer err sctxs
    iexists W64 0 + W64 1
    iframe i Hc cfg
    isplitl [u]
    · iexists _; iexact u
    iright
    isplitr
    · ipureintro; decide
    iexists sc
    rw [GMap.insert_empty]
    iframe Hm
    unfold sctxMade ctxFor
    iexists ctx, γx, cancel, mh, ch, γ
    iframe Hsc Hmh Hown Hctx Hcancel Hch
    ipureintro; exact hcap
  subst hk
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z c1.ListenClientUrls'.len by rw [hul1]; decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hm with ⟨%sc, Hm, Hsc⟩
  wp_auto
  -- the third loop: no URL for HTTP only
  ihave HF : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "Hc" ∷ p ↦ c1 ∗ "cfg" ∷ cfg_ptr ↦ p ∗ "%Hk" ∷ ⌜k = W64 0⌝ : IProp GF) $$ [i Hc cfg]
  · iexists W64 0; iframe; ipureintro; rfl
  wp_for HF
  subst Hk
  rw [h2, decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z (W64 0) from Int.lt_irrefl _)]
  (try simp only [Bool.false_eq_true, ↓reduceIte])
  wp_auto
  -- the serving context's listener
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply range_one
  iframe Hm
  iunfold sctxMade at Hsc
  icases Hsc with ⟨%ctx, %γx, %cancel, %mh, %ch, %γ, Hsc, #Hctx, #Hcancel, Hmh, #Hch, %hcap, Hown⟩
  iunfold ctxFor at Hsc
  wp_auto
  have accS : (p ↦ c1 : IProp GF) ⊢ structFieldRef Config go!"SocketOpts" p ↦ c1.SocketOpts' ∗
      (structFieldRef Config go!"SocketOpts" p ↦ c1.SocketOpts' -∗ p ↦ c1) := Access.access
  wp_apply wp_WithSocketOpts as %f1 #Hf1
  wp_apply wp_WithSkip as %f2 #Hf2
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  icases accS $$ Hc with ⟨Hso, Hback⟩
  ihave %hsn := typedPointsto_not_null $$ Hso
  rw [show ([f1, zero_val GoFunc].set (sint.nat (W64 (0 + 1))) f2) = [f1, f2] from rfl]
  obtain ⟨us, hus⟩ : ∃ us : List (go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions → go_etcd_io.etcd.client.pkg.v3.transport.ListenerOptions), us =
    [fun v => { v with socketOpts' := structFieldRef Config go!"SocketOpts" p }, fun v => { v with skipTLSInfoCheck' := true }] := ⟨_, rfl⟩
  have hso : (transport.optsOf us).socketOpts' = structFieldRef Config go!"SocketOpts" p := by rw [hus]; rfl
  have hti : (transport.optsOf us).tlsInfo' = null := by rw [hus]; rfl
  wp_apply wp_NewListener u.Scheme' _ _ [f1, f2] us
    (DFrac.own 1) (DFrac.own 1) c1.SocketOpts' (zeroValDef) u.Host' P Q hs3 hs2 hs1 h8 (by rw [hus]; exact Or.inl ⟨rfl, rfl⟩) $$ [Hap Hsl Hso] as %l %err ⟨-, Hso, -, Hl⟩
  · iframe Hap Hsl
    isplitr
    · rw [hus]
      iapply BigSepL2.bigSepL2_cons.2
      iframe Hf1
      iapply BigSepL2.bigSepL2_cons.2
      iframe Hf2
      iapply BigSepL2.bigSepL2_nil.2
      iempintro
    isplitl [Hso]
    · unfold transport.soptsAt
      rw [hso]
      iright; iexact Hso
    unfold transport.tlsAt
    ileft; ipureintro; exact hti
  iunfold transport.soptsAt at Hso
  rw [hso]
  icases Hso with (%hbad | Hso)
  · exact absurd hbad hsn
  ihave Hc := Hback $$ Hso
  try wp_auto
  icases Hl with (⟨%he, Hl⟩ | ⟨%hl, -, #He⟩)
  rotate_left
  · -- the listen fails
    ihave %hne := errReadable_ne _ $$ He
    cases err with
    | nil => exact absurd rfl hne
    | ok ei =>
      wp_auto
      iright
      iexists #()
      isplitr
      · ipureintro; rfl
      iintro Hm
      wp_auto
      iapply HΦ
      iframe Hc
      iright
      iframe He
      ipureintro; rfl
  subst he
  try wp_auto
  wp_apply wp_FDLimit $$ [] as %n %fe ⟨%hn, #Hfe⟩
  try wp_auto
  wp_bind (If _ _ _)
  iapply wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ p ↦ c1 ∗ cfg_ptr ↦ p ∗ sctx_ptr ↦ sc ∗ ∃ l' : GoInterface,
    sc ↦ ctxFor c1.logger' (GoInterface.ok ctx) cancel mh ch u l' ∗ lisServe l' (netAccepted u.Host' P Q))) $$ [Hc cfg sctx Hsc Hl fdLimit]
  · unfold ctxFor
    cases fe with
    | ok i =>
      wp_auto
      iframe Hc cfg sctx
      isplitr
      · ipureintro; rfl
      iexists l
      iframe Hsc Hl
    | nil =>
      have hn := hn rfl
      wp_auto
      by_cases hlow : uint.Z n ≤ 150
      · rw [decide_eq_true (show uint.Z n ≤ uint.Z (W64 150) from hlow)]
        wp_auto
        wp_apply wp_Uint64 as %f3 -
        wp_apply wp_Int as %f4 -
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %sl3 ⟨-, -⟩
        wp_auto
        wp_apply +noauto wp_Fatal c1.logger' _ _ $$ [] as %r %hF
        · iframe Hlg
        exact hF.elim
      rw [decide_eq_false (show ¬ uint.Z n ≤ uint.Z (W64 150) from hlow)]
      wp_auto
      have hb : 0 ≤ sint.Z (n - W64 150) ∧ sint.Z (n - W64 150) < 2 ^ 32 := by word
      wp_apply wp_LimitListener l _ u.Host' P Q hb $$ [Hl] as %l3 Hl
      · iframe Hl
      try wp_auto
      iframe Hc cfg sctx
      isplitr
      · ipureintro; rfl
      iexists l3
      iframe Hsc Hl
  iintro %w ⟨%hw, Hc, cfg, sctx, %l2, Hsc, Hl⟩
  subst hw
  iunfold ctxFor at Hsc
  wp_auto
  rw [h5]
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  wp_apply embed.range_nil
  try wp_auto
  rw [h6, h1]
  try wp_auto
  rw [decide_eq_false h7]
  try wp_auto
  rw [decide_eq_false h7]
  try wp_auto
  ileft
  isplitr
  · ipureintro; rfl
  iintro Hm
  iStructNamed Hsc
  ipersist lg
  ipersist l
  ipersist scheme
  ipersist addr
  ipersist network
  ipersist secure
  ipersist insecure
  ipersist httpOnly
  ipersist ctx
  ipersist cancel
  ipersist userHandlers
  ipersist serviceRegister
  ipersist serversC
  ipersist Hmh
  wp_auto
  iapply HΦ
  iframe Hc
  ileft
  isplitr
  · ipureintro; rfl
  iexists sc
  iframe Hm
  icases lisServe_closable l2 _ $$ Hl with ⟨Hl, #Hclos⟩
  unfold embed.ownServeCtx embed.isServeCtxBase
  simp only [named]
  iexists l2, ch, γ, mh
  iframe #
  iframe Hown Hl closeOnce wg
  ipureintro; exact hcap

end proof
end EtcdGrove
end Perennial
