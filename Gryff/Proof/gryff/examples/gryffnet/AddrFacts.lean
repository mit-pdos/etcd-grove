/- Lean-first (no Rocq counterpart).

# gryff: what a valid address is made of

The facts the protocol proofs used to decide on the fixed literal addresses (`127.0.0.1:700k`), now for
every valid address (`Net.addrOk`, which `WellFormed` checks of every address of the deployment):

* **the shape** (`addrOk_shape`): a valid `a` is `hostOf a ++ ":" ++ decimalNat (portNat a)`, the host
  without a colon, so that `strings.Split(a, ":")` is `[host, port]` (`split_addrOk`, `getD_one_split`);
* **the round trip** of `fmt.Sprintf("%s:%d", host(a), port(a))` (the client re-forms the master's
  address, the master each replica's): it gives `a` back (`sprintf_hostPort`, `sprintf_hostPort_sint`);
* **injectivity** (`eq_hostPort`): `a = ip ++ ":" ++ decimalNat n` (with no colon in `ip`) only for
  `ip = hostOf a` and `n = portNat a` (what `master/Addr.lean`'s `addrPort_replica` and
  `client/ConnectSpecs.lean`'s `masterAddr_port` decided on literals); `prefix_colon` (what
  `replica/ConnAddr.lean`'s `addr_split` did): a prefix `ip ++ ":"` of `a` is its host's;
* `RPCAddr` (`rpcAddrOf`): its host and port, when it is valid (`rpcAddrOf_host_port`);
* the port as the net extension sees it (`portOf_addrOk`, `portOf_eq_iff`) and the wildcards
  (`wildPort_any`, `wildPort_zero`, `lisAccepts_wild_iff`); with `WF.alone`, a wildcard at the
  wildcard address's port (the master's, a replica's, a replica's net/rpc address's) takes no other
  address of the deployment (`WF.port_alone`, `WF.lisAccepts_wild`);
* Go's `host` (the last colon's prefix) of a valid address is its host (`hostB_addrOk`).
(Copied from swiftpaxos's `AddrFacts.lean`, the deployments' address facts being the same.)
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Addrs

@[expose] public section

noncomputable section

namespace Perennial

namespace gryff_dist

open Net EtcdGrove.etcd_dist

/-! ## `splitBy` (as `etcd/dist/AddrPlain.lean`'s, which this part does not import) -/

theorem splitBy_ne_nil (sep : w8) : ∀ (s cur : GoString), splitBy sep s cur ≠ []
  | [], cur => by simp [splitBy]
  | d :: s, cur => by
    simp only [splitBy]
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd]; simp
    · rw [if_neg hd]; exact splitBy_ne_nil sep s (d :: cur)

theorem splitBy_one (sep : w8) : ∀ (s cur y : GoString), splitBy sep s cur = [y] →
    y = cur.reverse ++ s ∧ ∀ c ∈ s, c.toNat ≠ sep.toNat
  | [], cur, y, h => by
    simp only [splitBy, List.cons.injEq, and_true] at h
    subst h; simp
  | d :: s, cur, y, h => by
    simp only [splitBy] at h
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd] at h
      simp only [List.cons.injEq] at h
      exact absurd h.2 (splitBy_ne_nil sep s [])
    · rw [if_neg hd] at h
      obtain ⟨h1, h2⟩ := splitBy_one sep s (d :: cur) y h
      refine ⟨by simp [h1], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hd
      · exact h2 c hc

theorem splitBy_two (sep : w8) : ∀ (s cur x y : GoString), splitBy sep s cur = [x, y] →
    ∃ u d, s = u ++ d :: y ∧ d.toNat = sep.toNat ∧ x = cur.reverse ++ u ∧
      ∀ c ∈ u, c.toNat ≠ sep.toNat
  | [], cur, x, y, h => by simp [splitBy] at h
  | d :: s, cur, x, y, h => by
    simp only [splitBy] at h
    by_cases hd : d.toNat = sep.toNat
    · rw [if_pos hd] at h
      simp only [List.cons.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain ⟨hy1, -⟩ := splitBy_one sep s [] y hy
      simp only [List.reverse_nil, List.nil_append] at hy1
      exact ⟨[], d, by simp [hy1], hd, by simp [hx], by simp⟩
    · rw [if_neg hd] at h
      obtain ⟨u, e, hs, he, hx, hu⟩ := splitBy_two sep s (d :: cur) x y h
      refine ⟨d :: u, e, by simp [hs], he, by simp [hx], ?_⟩
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hd
      · exact hu c hc

/-! ## Decimals -/

theorem digitByte_toNat {d : Nat} (h : d < 10) : (fmt.digitByte d).toNat = 48 + d := by
  unfold fmt.digitByte
  simp only [W8, BitVec.toNat_ofInt]
  omega

theorem colon_not_mem_decimalNat (n : Nat) : (58 : w8) ∉ fmt.decimalNat n := by
  intro h
  have := fmt.decimalNat_digits n _ h
  have h58 : uint.Z (58 : w8) = 58 := rfl
  omega

theorem digitsVal_decimalNat (n : Nat) : digitsVal (fmt.decimalNat n) 0 = some n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hm : n % 10 < 10 := Nat.mod_lt _ (by decide)
    have hd : isDigit (fmt.digitByte (n % 10)) = true :=
      isDigit_true_of (by rw [digitByte_toNat hm]; omega) (by rw [digitByte_toNat hm]; omega)
    by_cases h : n < 10
    · rw [fmt.decimalNat_of_lt h]
      simp only [digitsVal, Nat.mod_eq_of_lt h] at hd ⊢
      rw [if_pos hd, digitByte_toNat h]
      simp
    · rw [fmt.decimalNat_of_ge (by omega), digitsVal_snoc _ _ 0 (n / 10) (ih (n / 10) (by omega)) hd,
        digitByte_toNat hm]
      congr 1
      omega

theorem decimalNat_inj {n m : Nat} (h : fmt.decimalNat n = fmt.decimalNat m) : n = m := by
  have h1 := digitsVal_decimalNat n
  rw [h, digitsVal_decimalNat m] at h1
  exact (Option.some.inj h1).symm

/-- The digits of a numeral, its first not `0` if it has more than one, are the decimal of its value. -/
theorem decimalNat_of_digitsVal : ∀ (k : Nat) (x : GoString) (n : Nat), x.length = k →
    digitsVal x 0 = some n → x ≠ [] →
    (x.length = 1 ∨ ∀ c, x.head? = some c → c.toNat ≠ 48) → fmt.decimalNat n = x := by
  intro k
  induction k with
  | zero => intro x n hl _ h; exact absurd (List.length_eq_zero_iff.mp hl) h
  | succ k ih =>
    intro x n hl hv _ hhead
    obtain ⟨y, c, rfl⟩ : ∃ y c, x = y ++ [c] := by
      rcases List.eq_nil_or_concat x with h | ⟨y, c, h⟩
      · subst h; simp at hl
      · exact ⟨y, c, by rw [h, List.concat_eq_append]⟩
    have hyl : y.length = k := by simp at hl; omega
    rw [digitsVal_append] at hv
    cases hy : digitsVal y 0 with
    | none => rw [hy] at hv; cases hv
    | some m =>
      rw [hy] at hv
      simp only [Option.bind_some, digitsVal] at hv
      split at hv
      · rename_i hc
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hcw : fmt.digitByte (c.toNat - 48) = c := by
          apply BitVec.eq_of_toNat_eq
          rw [digitByte_toNat (by omega)]
          omega
        rcases List.eq_nil_or_concat y with rfl | ⟨y', c', hyc⟩
        · simp only [digitsVal, Option.some.injEq] at hy
          subst hy
          rw [fmt.decimalNat_of_lt (by omega), show 0 * 10 + (c.toNat - 48) = c.toNat - 48 by omega, hcw]
          rfl
        · rw [List.concat_eq_append] at hyc
          subst hyc
          have hne : y' ++ [c'] ≠ [] := by simp
          have hhead' : ∀ d, (y' ++ [c']).head? = some d → d.toNat ≠ 48 := by
            rcases hhead with hh | hh
            · simp at hh
            · intro d hd
              apply hh d
              rw [List.head?_append]
              simp [hd]
          have hm := ih _ m hyl hy hne (Or.inr hhead')
          have hm0 : m ≠ 0 := by
            intro hm0
            subst hm0
            rw [fmt.decimalNat_of_lt (by decide)] at hm
            have := hhead' (fmt.digitByte 0) (by rw [← hm]; rfl)
            exact this (by rw [digitByte_toNat (by decide)])
          rw [fmt.decimalNat_of_ge (by omega), show (m * 10 + (c.toNat - 48)) / 10 = m by omega, hm,
            show (m * 10 + (c.toNat - 48)) % 10 = c.toNat - 48 by omega, hcw]
      · cases hv

/-- **A canonical numeral is the decimal of its value.** -/
theorem decimalNat_of_decNat {x : GoString} {n : Nat} (h : decNat x = some n) : fmt.decimalNat n = x := by
  match x, h with
  | [], h => simp [decNat] at h
  | [c], h => exact decimalNat_of_digitsVal _ [c] n rfl h (by simp) (Or.inl rfl)
  | c :: d :: s, h =>
    simp only [decNat] at h
    split at h
    · cases h
    · rename_i hc
      exact decimalNat_of_digitsVal _ _ n rfl h (by simp)
        (Or.inr (fun e he => by simp at he; subst he; exact hc))

/-! ## `strings.Split` at a colon -/

theorem colon_eq : (go!":" : GoString) = [(58 : w8)] := rfl

theorem splitAux_free (x : GoString) : ∀ (r f : GoString), (58 : w8) ∉ x →
    strings.splitAux [(58 : w8)] (x ++ r) f = strings.splitAux [(58 : w8)] r (f ++ x) := by
  induction x with
  | nil => intro r f _; simp
  | cons c x ih =>
    intro r f hx
    have hc : c ≠ 58 := fun e => hx (by simp [e])
    rw [List.cons_append, strings.splitAux]
    rw [if_neg (fun ⟨_, t, ht⟩ => hc (by simp at ht; exact ht.1.symm))]
    rw [ih r (f ++ [c]) (fun h => hx (List.mem_cons_of_mem _ h))]
    simp

theorem splitAux_colon (r f : GoString) :
    strings.splitAux [(58 : w8)] ((58 : w8) :: r) f = f :: strings.splitAux [(58 : w8)] r [] := by
  rw [strings.splitAux, if_pos ⟨by simp, by simp⟩]
  simp

theorem splitAux_nil (f : GoString) : strings.splitAux [(58 : w8)] [] f = [f] := by
  rw [strings.splitAux]

/-- `strings.Split(x ++ ":" ++ y, ":")` for `x` and `y` without a colon. -/
theorem split_colon {x y : GoString} (hx : (58 : w8) ∉ x) (hy : (58 : w8) ∉ y) :
    strings.split (x ++ (58 : w8) :: y) go!":" = [x, y] := by
  rw [colon_eq, strings.split, splitAux_free x _ [] hx, List.nil_append, splitAux_colon,
    show y = y ++ [] by simp, splitAux_free y _ [] hy, splitAux_nil]
  simp

/-! ## A valid address is `host:port` -/

/-- **The shape of a valid address**: its host (no colon), `:`, the decimal of its port, which is a
valid port; `strings.Split(a, ":")` is the two. -/
theorem addrOk_shape {a : GoString} (h : addrOk a = true) :
    a = hostOf a ++ (58 : w8) :: fmt.decimalNat (portNat a) ∧ (58 : w8) ∉ hostOf a ∧
      strings.split a go!":" = [hostOf a, fmt.decimalNat (portNat a)] ∧ portOk (portNat a) = true := by
  unfold addrOk at h
  cases hp : parseAddr a with
  | none => rw [hp] at h; cases h
  | some q =>
    obtain ⟨n1, n2, n3, n4, p⟩ := q
    rw [hp] at h
    simp only [Bool.and_eq_true] at h
    have hpn : portNat a = p := by unfold portNat; rw [hp]
    obtain ⟨ip, ps, -, -, -, -, hs, -, -, -, -, -, h5⟩ := Net.parseAddr_some hp
    obtain ⟨u, d, ha, hd, hu, hnc⟩ := splitBy_two 58 a [] ip ps hs
    simp only [List.reverse_nil, List.nil_append] at hu
    subst hu
    have hd' : d = (58 : w8) := BitVec.eq_of_toNat_eq hd
    subst hd'
    have hip : (58 : w8) ∉ ip := fun hm => hnc _ hm rfl
    have hps : (58 : w8) ∉ ps := (clean_of_decNat h5).2
    have hdec := decimalNat_of_decNat h5
    have hsplit : strings.split a go!":" = [ip, ps] := by rw [ha]; exact split_colon hip hps
    have hhost : hostOf a = ip := by unfold hostOf; rw [hsplit]; rfl
    rw [hhost, hpn, hdec]
    exact ⟨ha, hip, hsplit, h.2⟩

/-- A valid address's host is not empty (its four octets). -/
theorem hostOf_ne_nil {a : GoString} (h : addrOk a = true) : hostOf a ≠ [] := by
  intro hn
  have hs := (addrOk_shape h).1
  rw [hn, List.nil_append] at hs
  unfold addrOk at h
  cases hp : parseAddr a with
  | none => rw [hp] at h; cases h
  | some q =>
    obtain ⟨n1, n2, n3, n4, p⟩ := q
    obtain ⟨ip, ps, x1, x2, x3, x4, hsp, h4, -⟩ := Net.parseAddr_some hp
    rw [hs, splitBy, if_pos rfl] at hsp
    obtain ⟨hip, -⟩ := List.cons.inj hsp
    rw [← hip] at h4
    simp [splitBy] at h4

/-- A valid address's port, in decimal, parses back (`decNat`) to its value. -/
theorem decNat_portNat {a : GoString} (h : addrOk a = true) :
    decNat (fmt.decimalNat (portNat a)) = some (portNat a) := by
  unfold addrOk at h
  cases hp : parseAddr a with
  | none => rw [hp] at h; cases h
  | some q =>
    obtain ⟨n1, n2, n3, n4, p⟩ := q
    have hpn : portNat a = p := by unfold portNat; rw [hp]
    obtain ⟨ip, ps, -, -, -, -, -, -, -, -, -, -, h5⟩ := Net.parseAddr_some hp
    rw [hpn, decimalNat_of_decNat h5, h5]

theorem portNat_le {a : GoString} (h : addrOk a = true) : 1 ≤ portNat a ∧ portNat a ≤ 65535 := by
  have := (addrOk_shape h).2.2.2
  simp only [portOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at this
  omega

theorem split_addrOk {a : GoString} (h : addrOk a = true) :
    strings.split a go!":" = [hostOf a, fmt.decimalNat (portNat a)] := (addrOk_shape h).2.2.1

/-- What the replica's `waitForPeerConnections` takes as its port (`strings.Split(a, ":")[1]`). -/
theorem getD_one_split {a : GoString} (h : addrOk a = true) :
    (strings.split a [(58 : w8)]).getD 1 [] = fmt.decimalNat (portNat a) := by
  rw [← colon_eq, split_addrOk h]; rfl

/-- **Injectivity**: `ip ++ ":" ++ decimalNat n` (no colon in `ip`) is a valid `a` only for its host
and port. -/
theorem eq_hostPort {a ip : GoString} {n : Nat} (ha : addrOk a = true) (hip : (58 : w8) ∉ ip)
    (h : a = ip ++ (58 : w8) :: fmt.decimalNat n) : ip = hostOf a ∧ n = portNat a := by
  have h1 := split_addrOk ha
  rw [h, split_colon hip (colon_not_mem_decimalNat n)] at h1
  simp only [List.cons.injEq, and_true] at h1
  rw [← h] at h1
  exact ⟨h1.1, decimalNat_inj h1.2⟩

/-- **The round trip** of `fmt.Sprintf("%s:%d", host(a), port(a))` on a valid `a` (the port as a
`uint64`, `%d` writing `uint.Z`). -/
theorem sprintf_hostPort {a : GoString} (h : addrOk a = true) :
    hostOf a ++ go!":" ++ fmt.decimal (uint.Z (W64 (portNat a : Int))) = a := by
  have hle := portNat_le h
  have hz : uint.Z (W64 (portNat a : Int)) = (portNat a : Int) := by word
  rw [hz, fmt.decimal_natCast, colon_eq]
  simpa using (addrOk_shape h).1.symm

/-- The round trip, the port as an `int` (`int(port(a))`, `%d` writing `sint.Z`). -/
theorem sprintf_hostPort_sint {a : GoString} (h : addrOk a = true) :
    hostOf a ++ go!":" ++ fmt.decimal (sint.Z (W64 (portNat a : Int))) = a := by
  have hle := portNat_le h
  have hz : sint.Z (W64 (portNat a : Int)) = (portNat a : Int) := by word
  rw [hz, fmt.decimal_natCast, colon_eq]
  simpa using (addrOk_shape h).1.symm

/-- The value Go's `port(a)` computes, as a `uint64`: below `2 ^ 16`. -/
theorem uint_portNat {a : GoString} (h : addrOk a = true) :
    uint.nat (W64 (portNat a : Int)) = portNat a := by
  have := portNat_le h
  word

/-- Two valid addresses' ports, as `uint64`s, are equal exactly when they are. -/
theorem W64_portNat_inj {a b : GoString} (ha : addrOk a = true) (hb : addrOk b = true) :
    W64 (portNat a : Int) = W64 (portNat b : Int) ↔ portNat a = portNat b := by
  have := portNat_le ha
  have := portNat_le hb
  constructor
  · intro e
    have := congrArg (fun w : w64 => uint.nat w) e
    rw [uint_portNat ha, uint_portNat hb] at this
    exact this
  · intro e; rw [e]

/-- **A prefix `ip ++ ":"` of a valid `a` is its host's** (`a` has one colon), and `a` splits there. -/
theorem prefix_colon {a ip : GoString} (ha : addrOk a = true) (hp : ip ++ [(58 : w8)] <+: a) :
    ip = hostOf a ∧ strings.split a [(58 : w8)] = [ip, fmt.decimalNat (portNat a)] ∧
      ip ++ [(58 : w8)] ++ fmt.decimalNat (portNat a) = a := by
  obtain ⟨hs, hh, hsplit, -⟩ := addrOk_shape ha
  obtain ⟨t, ht⟩ := hp
  -- the only colon of `a` is after its host
  have hone : ∀ i, a[i]? = some (58 : w8) → i = (hostOf a).length := by
    intro i hi
    rw [hs] at hi
    rcases Nat.lt_trichotomy i (hostOf a).length with hlt | heq | hgt
    · rw [List.getElem?_append_left hlt] at hi
      exact absurd (List.mem_of_getElem? hi) hh
    · exact heq
    · rw [List.getElem?_append_right (by omega)] at hi
      obtain ⟨j, hj⟩ : ∃ j, i - (hostOf a).length = j + 1 := ⟨i - (hostOf a).length - 1, by omega⟩
      rw [hj, List.getElem?_cons_succ] at hi
      exact absurd (List.mem_of_getElem? hi) (colon_not_mem_decimalNat _)
  have hipl : ip.length = (hostOf a).length := by
    apply hone
    rw [← ht]
    simp
  have hip : ip = hostOf a := by
    have h1 : a.take ip.length = ip := by rw [← ht]; simp
    have h2 : a.take (hostOf a).length = hostOf a := by
      have := List.take_left' (l₁ := hostOf a) (l₂ := (58 : w8) :: fmt.decimalNat (portNat a)) rfl
      rwa [← hs] at this
    rw [← h1, hipl, h2]
  subst hip
  refine ⟨rfl, ?_, ?_⟩
  · rw [← colon_eq]; exact hsplit
  · rw [List.append_assoc, List.singleton_append]; exact hs.symm

/-! ## `RPCAddr` -/

theorem rpcAddrOf_eq (a : GoString) :
    rpcAddrOf a = hostOf a ++ (58 : w8) :: fmt.decimalNat (portNat a + rpcOff) := by
  unfold rpcAddrOf; rw [colon_eq]; simp

/-- **`RPCAddr(a)`'s host and port**, when it is valid: `a`'s host, `a`'s port plus 1000. -/
theorem rpcAddrOf_host_port {a : GoString} (ha : addrOk a = true) (hr : addrOk (rpcAddrOf a) = true) :
    hostOf (rpcAddrOf a) = hostOf a ∧ portNat (rpcAddrOf a) = portNat a + rpcOff := by
  obtain ⟨h1, h2⟩ := eq_hostPort hr (addrOk_shape ha).2.1 (rpcAddrOf_eq a)
  exact ⟨h1.symm, h2.symm⟩

/-! ## Ports and wildcards in the net extension -/

theorem dropWhile_free (u r : GoString) (hu : (58 : w8) ∉ u) :
    (u ++ (58 : w8) :: r).dropWhile (fun c => decide (c ≠ (58 : w8))) = (58 : w8) :: r := by
  induction u with
  | nil => simp
  | cons c u ih =>
    have hc : c ≠ 58 := fun e => hu (by simp [e])
    rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using hc)]
    exact ih (fun h => hu (List.mem_cons_of_mem _ h))

/-- The net extension's port of a valid address (`Net.portOf`) is the decimal of `portNat`. -/
theorem portOf_addrOk {a : GoString} (h : addrOk a = true) :
    portOf a = some (fmt.decimalNat (portNat a)) := by
  obtain ⟨hs, hh, -, -⟩ := addrOk_shape h
  have hd := dropWhile_free (hostOf a) (fmt.decimalNat (portNat a)) hh
  rw [← hs] at hd
  unfold portOf
  rw [hd]

theorem portOf_eq_iff {a b : GoString} (ha : addrOk a = true) (hb : addrOk b = true) :
    portOf a = portOf b ↔ portNat a = portNat b := by
  rw [portOf_addrOk ha, portOf_addrOk hb]
  constructor
  · intro e; exact decimalNat_inj (Option.some.inj e)
  · intro e; rw [e]

theorem stripPrefix_append : ∀ (p r : GoString), stripPrefix p (p ++ r) = some r
  | [], r => rfl
  | c :: p, r => by simp [stripPrefix, stripPrefix_append p r]

/-- The master's listener `":p"` (the fork's `master.Run`). -/
theorem wildPort_any (p : GoString) : wildPort (go!":" ++ p) = some p := by
  unfold wildPort; rw [stripPrefix_append]; rfl

/-- A replica's listener `"0.0.0.0:p"` (`waitForPeerConnections`). -/
theorem wildPort_zero (p : GoString) : wildPort (go!"0.0.0.0:" ++ p) = some p := by
  unfold wildPort
  rw [stripPrefix_append]
  have : stripPrefix go!":" (go!"0.0.0.0:" ++ p) = none := by
    simp [stripPrefix]
  rw [this]; rfl

/-- The port of the master's listener `":p"` (as the net extension reads an address's port). -/
theorem portOf_any (p : GoString) : portOf (go!":" ++ p) = some p := by
  have h := dropWhile_free [] p (List.not_mem_nil)
  rw [List.nil_append] at h
  unfold portOf; rw [colon_eq, List.singleton_append, h]

/-- The port of a replica's listener `"0.0.0.0:p"`. -/
theorem portOf_zero (p : GoString) : portOf (go!"0.0.0.0:" ++ p) = some p := by
  have h := dropWhile_free go!"0.0.0.0" p (by decide)
  have e : (go!"0.0.0.0:" ++ p : GoString) = go!"0.0.0.0" ++ (58 : w8) :: p := by rfl
  unfold portOf; rw [e, h]

/-- The master's listener at a valid address's port may be listened at. -/
theorem listenOk_any {a : GoString} (h : addrOk a = true) :
    listenOk (go!":" ++ fmt.decimalNat (portNat a)) = true := by
  have hw : wildOk (go!":" ++ fmt.decimalNat (portNat a)) = true := by
    unfold wildOk; rw [wildPort_any]; simp only [decNat_portNat h]; exact (addrOk_shape h).2.2.2
  unfold listenOk; rw [hw, Bool.or_true]

/-- A replica's listener at a valid address's port may be listened at. -/
theorem listenOk_zero {a : GoString} (h : addrOk a = true) :
    listenOk (go!"0.0.0.0:" ++ fmt.decimalNat (portNat a)) = true := by
  have hw : wildOk (go!"0.0.0.0:" ++ fmt.decimalNat (portNat a)) = true := by
    unfold wildOk; rw [wildPort_zero]; simp only [decNat_portNat h]; exact (addrOk_shape h).2.2.2
  unfold listenOk; rw [hw, Bool.or_true]

/-- Two wildcard listeners at different ports take no address in common. -/
theorem wild_disj {l1 l2 p1 p2 : GoString} (h1 : wildPort l1 = some p1) (h2 : wildPort l2 = some p2)
    (hp1 : portOf l1 = some p1) (hp2 : portOf l2 = some p2) (hne : p1 ≠ p2) :
    ∀ a, lisAccepts l1 a → ¬ lisAccepts l2 a := by
  intro a ha hb
  unfold lisAccepts at ha hb
  rcases ha with rfl | ⟨q, hq, ha⟩
  · rcases hb with heq | ⟨r, hr, hb⟩
    · subst heq; rw [h1] at h2; cases h2; exact hne rfl
    · rw [hp1] at hb; cases hb; rw [h2] at hr; cases hr; exact hne rfl
  · rcases hb with rfl | ⟨r, hr, hb⟩
    · rw [hp2] at ha; cases ha; rw [h1] at hq; cases hq; exact hne rfl
    · rw [ha] at hb; cases hb; rw [h1] at hq; cases hq; rw [h2] at hr; cases hr; exact hne rfl

/-- A wildcard listener (`wildPort la = some p`) takes a valid address exactly when the address has
its port. -/
theorem lisAccepts_wild_iff {la p a : GoString} (hw : wildPort la = some p) (ha : addrOk a = true) :
    lisAccepts la a ↔ portOf a = some p := by
  unfold lisAccepts
  constructor
  · rintro (rfl | ⟨q, hq, hpq⟩)
    · rw [Net.addrOk_wildPort ha] at hw; cases hw
    · rw [hw] at hq; cases hq; exact hpq
  · intro h; exact Or.inr ⟨p, hw, h⟩

/-! ## A well-formed deployment's wildcards (the master's, each replica's and its net/rpc address's) -/

theorem Deployment.wildAddrs_sub (d : Deployment) : ∀ w ∈ d.wildAddrs, w ∈ d.allAddrs := by
  intro w hw
  unfold Deployment.wildAddrs at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact d.addrs_sub _ d.mem_addrs_master
  · obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hw
    rcases hw with rfl | rfl
    · exact d.addrs_sub _ (d.mem_addrs_replica ha)
    · exact d.rpcAddrs_sub _ (List.mem_map_of_mem ha)

theorem Deployment.master_wild (d : Deployment) : d.master ∈ d.wildAddrs := List.mem_cons_self

theorem Deployment.replica_wild (d : Deployment) {a : GoString} (ha : a ∈ d.replicas) :
    a ∈ d.wildAddrs :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩)

theorem Deployment.rpc_wild (d : Deployment) {a : GoString} (ha : a ∈ d.replicas) :
    rpcAddrOf a ∈ d.wildAddrs :=
  List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, by simp⟩)

/-- **A wildcard address's port is its own** among the deployment's addresses. -/
theorem Deployment.WF.port_alone {d : Deployment} (hD : d.WF) {w a : GoString} (hw : w ∈ d.wildAddrs)
    (ha : a ∈ d.allAddrs) (h : portNat a = portNat w) : a = w := by
  exact Classical.byContradiction fun hne => hD.alone w hw a ha hne h

/-- **A wildcard at a wildcard address's port takes no other address of the deployment.** -/
theorem Deployment.WF.lisAccepts_wild {d : Deployment} (hD : d.WF) {w a la : GoString}
    (hw : w ∈ d.wildAddrs) (ha : a ∈ d.allAddrs)
    (hla : wildPort la = some (fmt.decimalNat (portNat w)))
    (h : lisAccepts la a) : a = w := by
  have hok := hD.ok a ha
  have hwok := hD.ok w (d.wildAddrs_sub w hw)
  rw [lisAccepts_wild_iff hla hok, ← portOf_addrOk hwok, portOf_eq_iff hok hwok] at h
  exact hD.port_alone hw ha h

/-! ## Go's `host`: up to the last colon -/

theorem hostAux_free (x y : GoString) (hy : (58 : w8) ∉ y) :
    ∀ k, k ≤ y.length → hostAux (x ++ (58 : w8) :: y) (x.length + 1 + k) = x := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Nat.add_zero, hostAux]
    have : (x ++ (58 : w8) :: y)[x.length]? = some (W8 58) := by simp
    rw [if_pos this]; simp
  | succ k ih =>
    intro hk
    rw [show x.length + 1 + (k + 1) = (x.length + 1 + k) + 1 by omega, hostAux]
    have hget : (x ++ (58 : w8) :: y)[x.length + 1 + k]? = y[k]? := by
      rw [List.getElem?_append_right (by omega)]
      simp [show x.length + 1 + k - x.length = k + 1 by omega]
    rw [hget, ih (by omega)]
    split
    · rename_i h
      exact absurd (List.mem_of_getElem? h) (by simpa using hy)
    · rfl

/-- **Go's `host` of a valid address** is its host. -/
theorem hostB_addrOk {a : GoString} (h : addrOk a = true) : hostB a = hostOf a := by
  obtain ⟨hs, -, -, -⟩ := addrOk_shape h
  have hd := colon_not_mem_decimalNat (portNat a)
  unfold hostB
  conv => lhs; rw [hs]
  rw [show (hostOf a ++ (58 : w8) :: fmt.decimalNat (portNat a)).length =
    (hostOf a).length + 1 + (fmt.decimalNat (portNat a)).length by simp; omega]
  exact hostAux_free _ _ hd _ (Nat.le_refl _)

end gryff_dist

end Perennial
