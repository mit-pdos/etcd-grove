package main

import (
	"fmt"
	"go/types"
	"slices"
	"sort"
	"strings"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// -whole: the roots are the program's entry points. Everything a root's process computes with was then made by a package
// initializer or by a function the root reaches, so an edge of the call graph is followed only if what it needs exists:
//
//   - a call of a function value enters only a function that a reached function, or one that the initializers reach, mentions
//     as a value (a closure: where it is made; a method value: its `$bound` closure; a method expression: its `$thunk`);
//
//   - an interface call enters only a method of a concrete type that such a function converts to an interface, or of a type
//     that reflection can take out of such a value (an element, a field, a key, the pointer to a named type, transitively);
//
//   - a function that an initializer only stores in a package variable, or gives to sync.OnceFunc, OnceValue or OnceValues whose
//     result it only stores there, exists for a root (or for the initializers) that mentions the variable;
//
//   - code that runs only after an assertion to a concrete type succeeded (`x, ok := i.(T)` and the branch ok, a case of a
//     type switch, what follows `i.(T)`) runs only if T is such a type; to an interface, only if such a type implements it;
//
//   - facts.go: what named fields never hold.
//
//   - a function mentioned as a value counts as called, as in main.go, but where it is only stored in a
//     variable, field, element or map: it then runs when a call of a function value enters it, or when a value of its type is
//     given to a function without a Go body, to package runtime or, by way of an interface, to (reflect.Value).Call (handed);
//
//   - a call for which VTA has no callee at all enters every function, or method, of the right type that exists (not in package
//     runtime: what it calls was handed to it, which the rule before this one follows).
//
// It is one fixpoint: the functions reached decide what exists, which decides what is reached.
// "What the initializers reach" is the same fixpoint from every package's init, imported by the root or not. What they leave
// running or registered (go statements, finalizers and cleanups) counts as reached from every root.
//
// The assumptions, besides main.go's:
//   - a root is given no function, interface, channel or pointer (checked on the types of its parameters);
//   - what package runtime and internal/runtime make exists, called or not (the compiler and linkname call it);
//   - no value is made by reflection, unsafe or assembly out of a type that no value above has: in particular not from a
//     function type's parameter (reflect.MakeFunc, Type.In). The reached functions that call these two are printed.
type world struct {
	avail map[*ssa.Function]bool // mentioned as a value
	made  typeutil.Map           // concrete types an interface may hold
	// interfaces that a type of made implements, and those that none did when it had so many types
	implemented, missing typeutil.Map
	next                 map[[2]*ssa.Function]bool // the edges followed
	entered              map[*ssa.Function]bool    // by something else than a call by name
	open                 typeutil.Map              // the types of made that reflection can take out and call: no unexported field on the way
	broken               map[*fact]string          // facts.go: the checked facts that do not hold, and why
}

func newWorld() *world {
	return &world{avail: map[*ssa.Function]bool{}, broken: map[*fact]string{}, entered: map[*ssa.Function]bool{}, next: map[[2]*ssa.Function]bool{}}
}

// exists: may an interface hold a value of type t, or, if t is an interface, one that implements it?
func (a *analysis) exists(t types.Type, base, w *world) bool {
	if i, ok := t.Underlying().(*types.Interface); ok {
		for _, x := range []*world{w, base} {
			if x == nil {
				continue
			}
			if x.implemented.At(t) != nil {
				return true
			}
			n, _ := x.missing.At(t).(int)
			if x.made.Len() == n {
				continue
			}
			found := false
			x.made.Iterate(func(m types.Type, _ any) {
				found = found || !types.IsInterface(m) && types.Implements(m, i)
			})
			if found {
				x.implemented.Set(t, true)
				return true
			}
			x.missing.Set(t, x.made.Len())
		}
		return false
	}
	return w.made.At(t) != nil || base != nil && base.made.At(t) != nil
}

// make records that a value of type t is in an interface, and what reflection can take out of it.
func (w *world) make(t types.Type) bool {
	if w.made.At(t) != nil {
		return false
	}
	w.made.Set(t, true)
	if n, ok := types.Unalias(t).(*types.Named); ok && !types.IsInterface(n) {
		w.make(types.NewPointer(n))
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		w.make(u.Elem())
	case *types.Slice:
		w.make(u.Elem())
	case *types.Array:
		w.make(u.Elem())
	case *types.Chan:
		w.make(u.Elem())
	case *types.Map:
		w.make(u.Key())
		w.make(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			w.make(u.Field(i).Type())
		}
	}
	return true
}

// opened is make for open. A function in an unexported field is out of its reach (Call and Interface
// panic).
func (w *world) opened(t types.Type) {
	if w.open.At(t) != nil {
		return
	}
	w.open.Set(t, true)
	switch u := t.Underlying().(type) {
	case *types.Map:
		w.opened(u.Key())
		w.opened(u.Elem())
	case interface{ Elem() types.Type }: // pointer, slice, array, channel
		w.opened(u.Elem())
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			if f := u.Field(i); f.Exported() || f.Embedded() {
				w.opened(f.Type())
			}
		}
	}
}

// handed: the function values that a call gives to code that is not followed. A function written there is followed already
// (main.go's first rule); of any other value only the type is known, and every existing function of the type is entered:
//   - an argument of a function without a Go body or of package runtime (runtime.SetFinalizer(x, s.f));
//   - for (reflect.Value).Call and CallSlice, whatever reflection can take out of an interface.
func (a *analysis) handed(c *ssa.CallCommon, g *ssa.Function, base, w *world, add func(*ssa.Function)) {
	every := func(ok func(t types.Type) bool) {
		for _, x := range []*world{w, base} {
			if x == nil {
				continue
			}
			for f := range x.avail {
				if f.Signature.Recv() == nil && ok(f.Signature) {
					add(f)
				}
			}
		}
	}
	// a value of a named function type is in the map under its name
	in := func() func(types.Type) bool {
		sigs := &typeutil.Map{}
		for _, x := range []*world{w, base} {
			if x != nil {
				x.open.Iterate(func(t types.Type, _ any) {
					if s, ok := t.Underlying().(*types.Signature); ok {
						sigs.Set(s, true)
					}
				})
			}
		}
		return func(t types.Type) bool { return sigs.At(t) != nil }
	}
	if s := g.String(); s == "(reflect.Value).Call" || s == "(reflect.Value).CallSlice" {
		every(in())
		return
	}
	if len(g.Blocks) > 0 && !inRuntime(g) {
		return
	}
	for _, v := range c.Args {
	strip:
		for {
			switch x := v.(type) {
			case *ssa.ChangeType:
				v = x.X
			case *ssa.MakeInterface:
				v = x.X
			case *ssa.ChangeInterface:
				v = x.X
			default:
				break strip
			}
		}
		switch v.(type) {
		case *ssa.Function, *ssa.MakeClosure, *ssa.Const:
			continue
		}
		switch t := v.Type().Underlying().(type) {
		case *types.Signature:
			every(func(u types.Type) bool { return types.Identical(t, u) })
		case *types.Interface:
			every(in())
		}
	}
}

// see records what the instruction makes: the function values it mentions and the type it converts to an interface.
// A function that an initializer leaves in package variables only (homes) counts once one of them is mentioned.
func (w *world) see(in ssa.Instruction, homes *homes, value func(*ssa.Function)) bool {
	changed := false
	if m, ok := in.(*ssa.MakeInterface); ok {
		changed = w.make(m.X.Type())
	}
	if m, ok := in.(*ssa.MakeInterface); ok {
		w.opened(m.X.Type())
	}
	call, isCall := in.(ssa.CallInstruction)
	for _, op := range in.Operands(nil) {
		if v, ok := (*op).(*ssa.Global); ok && homes != nil && !homes.kept[in] {
			for _, g := range homes.in[v] {
				if value != nil {
					value(g)
				}
				if !w.avail[g] {
					w.avail[g], changed = true, true
				}
			}
		}
		if g, ok := (*op).(*ssa.Function); ok {
			if homes != nil && homes.kept[in] {
				continue
			}
			if value != nil && !onlyStored(in, g) {
				value(g)
			}
			if !(isCall && op == &call.Common().Value) && !w.avail[g] {
				w.avail[g], changed = true, true
			}
		}
	}
	return changed
}

// onlyStored: in stores g, or makes a closure or a converted value of it that is only stored. Nothing is called there: g then exists,
// and runs when a call of a function value enters it.
func onlyStored(in ssa.Instruction, g ssa.Value) bool {
	switch x := in.(type) {
	case *ssa.Store, *ssa.MapUpdate:
		return true
	case *ssa.MakeClosure, *ssa.ChangeType:
		for _, r := range *x.(ssa.Value).Referrers() {
			if !onlyStored(r, x.(ssa.Value)) {
				return false
			}
		}
		return true
	}
	return false
}

// homes: the function values that package initializers only store in package variables.
//
//	var hook = func() { ... }
//	var once = sync.OnceFunc(func() { ... })  // and OnceValue, OnceValues
//
// Whoever calls one, directly or through the function that OnceFunc returns, got it from the variable. The three functions
// of package sync are named here because they keep their argument to themselves (sync/oncefunc.go): they call it when their
// result is called, and do nothing else with it.
type homes struct {
	in   map[*ssa.Global][]*ssa.Function
	kept map[ssa.Instruction]bool // the instructions that take the function to the variable
}

func (a *analysis) findHomes() *homes {
	h := &homes{map[*ssa.Global][]*ssa.Function{}, map[ssa.Instruction]bool{}}
	for _, p := range a.prog.AllPackages() {
		f := p.Func("init")
		if f == nil {
			continue
		}
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				call, isCall := in.(ssa.CallInstruction)
				for _, op := range in.Operands(nil) {
					g, ok := (*op).(*ssa.Function)
					if !ok || isCall && op == &call.Common().Value {
						continue
					}
					way, at, v := []ssa.Instruction{in}, in, ssa.Value(g)
					var home *ssa.Global
				follow:
					for {
						var next ssa.Value
						switch x := at.(type) {
						case *ssa.Store:
							if x.Val == v {
								home, _ = x.Addr.(*ssa.Global)
							}
							break follow
						case *ssa.MakeClosure:
							if x.Fn != v {
								break follow
							}
							next = x
						case *ssa.ChangeType:
							next = x
						case *ssa.Call:
							c := x.Call.StaticCallee()
							if c == nil || !onceOf(c) || len(x.Call.Args) != 1 {
								break follow
							}
							next = x
						default:
							break follow
						}
						if rs := *next.Referrers(); len(rs) == 1 {
							at, v = rs[0], next
							way = append(way, at)
							continue
						}
						break
					}
					if home == nil {
						continue
					}
					h.in[home] = append(h.in[home], g)
					for _, i := range way {
						h.kept[i] = true
					}
				}
			}
		}
	}
	return h
}

func onceOf(f *ssa.Function) bool {
	if o := f.Origin(); o != nil {
		f = o
	}
	return f.String() == "sync.OnceFunc" || f.String() == "sync.OnceValue" || f.String() == "sync.OnceValues"
}

func recvType(f *ssa.Function) types.Type {
	if f.Signature.Recv() != nil {
		return f.Signature.Recv().Type()
	}
	if len(f.Params) > 0 {
		return f.Params[0].Type()
	}
	return nil
}

// reachWhole is reach with the rules above; base is what the initializers made.
func (a *analysis) reachWhole(seeds []*ssa.Function, base *world) (map[*ssa.Function]*ssa.Function, []string, *world) {
	w := newWorld()
	parent := map[*ssa.Function]*ssa.Function{}
	refl := map[string]bool{}
	for _, f := range seeds {
		parent[f], w.entered[f] = nil, true
	}
	if base != nil {
		for _, f := range seeds {
			given := map[types.Type]bool{}
			entry(f, given)
			for t := range given {
				for _, fc := range a.facts.list {
					if fc.check && types.Identical(t, fc.field) {
						w.broken[fc] = f.String() + " is given one"
					}
				}
			}
		}
	}
	exposed := map[*ssa.Function]bool{} // for passed: may be called from somewhere we do not see
	for _, f := range seeds {
		exposed[f] = true
	}
	if base != nil {
		for f := range base.avail {
			exposed[f] = true
		}
	}
	for changed := true; changed; {
		changed = false
		ev := a.newEval(base, w, parent)
		work := make([]*ssa.Function, 0, len(parent))
		for f := range parent {
			work = append(work, f)
		}
		sort.Slice(work, func(i, j int) bool { return work[i].String() < work[j].String() })
		for len(work) > 0 {
			f := work[0]
			work = work[1:]
			add := func(g *ssa.Function) {
				if a.cut[g] || a.cutEdge[[2]*ssa.Function{f, g}] {
					return
				}
				w.next[[2]*ssa.Function{f, g}] = true
				if _, ok := parent[g]; !ok {
					parent[g] = f
					work = append(work, g)
					changed = true
				}
			}
			enter := func(g *ssa.Function) {
				add(g)
				if !w.entered[g] {
					w.entered[g], changed = true, true
				}
			}
			edges := a.edgesOf(f)
			fl := ev.flow(f)
			for _, b := range f.Blocks {
				if !fl.in[b.Index] {
					continue
				}
				for _, in := range b.Instrs {
					if t, ok := in.(*ssa.TypeAssert); ok && !t.CommaOk && !a.exists(t.AssertedType, base, w) {
						break // it panics
					}
					if w.see(in, a.homes, add) {
						changed = true
					}
					if ev.stored(in, fl) {
						changed = true
					}
					site, ok := in.(ssa.CallInstruction)
					if !ok {
						continue
					}
					c := site.Common()
					dynamic := !c.IsInvoke() && c.StaticCallee() == nil
					if dynamic {
						for g := range w.avail {
							exposed[g] = true
						}
						if !a.plain && a.passed(c.Value, parent, exposed, map[passKey]bool{}) {
							continue
						}
					}
					if len(edges[site]) == 0 && c.StaticCallee() == nil && !inRuntime(f) {
						a.anyCallee(c, base, w, enter)
					}
					for _, e := range edges[site] {
						g := e.Callee.Func
						if dynamic && !w.avail[g] && !(base != nil && base.avail[g]) {
							continue
						}
						if c.IsInvoke() {
							if t := recvType(g); t != nil && !a.exists(t, base, w) {
								continue
							}
						}
						switch g.String() {
						case "(reflect.Value).Call", "(reflect.Value).CallSlice", "reflect.MakeFunc", "(*reflect.rtype).In":
							refl[g.String()+" in "+f.String()] = true
						}
						if !inRuntime(f) {
							a.handed(c, g, base, w, enter)
						}
						if c.StaticCallee() == g {
							add(g)
						} else {
							enter(g)
						}
					}
				}
			}
			for _, e := range edges[nil] {
				enter(e.Callee.Func)
			}
		}
	}
	var rs []string
	for r := range refl {
		rs = append(rs, r)
	}
	sort.Strings(rs)
	a.last = a.newEval(base, w, parent)
	return parent, rs, w
}

// implements is types.Implements, remembered.
func (a *analysis) implements(m types.Type, i *types.Interface) bool {
	k := implKey{m, i}
	r, ok := a.impl[k]
	if !ok {
		r = types.Implements(m, i)
		if a.impl == nil {
			a.impl = map[implKey]bool{}
		}
		a.impl[k] = r
	}
	return r
}

type implKey struct {
	m types.Type
	i *types.Interface
}

// anyCallee: VTA has no callee for the call. The value may have come out of code that VTA does not follow (unsafe: sync/atomic's
// Pointer and Value): it enters every function of its type that exists, every method of a type that exists.
func (a *analysis) anyCallee(c *ssa.CallCommon, base, w *world, add func(*ssa.Function)) {
	if _, ok := c.Value.(*ssa.Builtin); ok {
		return
	}
	for _, x := range []*world{w, base} {
		if x == nil {
			continue
		}
		if !c.IsInvoke() {
			for g := range x.avail {
				if g.Signature.Recv() == nil && types.Identical(g.Signature, c.Value.Type().Underlying()) {
					add(g)
				}
			}
			continue
		}
		i := c.Value.Type().Underlying().(*types.Interface)
		x.made.Iterate(func(m types.Type, _ any) {
			if types.IsInterface(m) || !a.implements(m, i) {
				return
			}
			if s := a.prog.MethodSets.MethodSet(m).Lookup(c.Method.Pkg(), c.Method.Name()); s != nil {
				if g := a.prog.MethodValue(s); g != nil {
					add(g)
				}
			}
		})
	}
}

// edge: a followed edge of the call graph, and how many callees its call has.
type edge struct {
	to    *ssa.Function
	width int
}

// followed: the edges that the last reachWhole followed, and the widths there are.
func (a *analysis) followed() (map[*ssa.Function][]edge, []int) {
	next := map[*ssa.Function][]edge{}
	followed := a.last.w.next
	widths := []int{}
	for f := range a.last.reached {
		m := map[*ssa.Function]int{}
		for site, es := range a.edgesOf(f) {
			n := 0
			for _, e := range es {
				if followed[[2]*ssa.Function{f, e.Callee.Func}] {
					n++
				}
			}
			if site != nil && site.Common().StaticCallee() != nil {
				n = 1
			}
			for _, e := range es {
				g := e.Callee.Func
				if followed[[2]*ssa.Function{f, g}] && (m[g] == 0 || n < m[g]) {
					m[g] = n
				}
			}
		}
		for g, n := range m {
			next[f] = append(next[f], edge{g, n})
			widths = append(widths, n)
		}
		l := next[f]
		sort.Slice(l, func(i, j int) bool { return l[i].to.String() < l[j].to.String() })
	}
	for e := range followed {
		if slices.ContainsFunc(next[e[0]], func(x edge) bool { return x.to == e[1] }) {
			continue
		}
		n := len(a.fns) // anyCallee's, handed's
		for _, b := range e[0].Blocks {
			for _, in := range b.Instrs {
				for _, op := range in.Operands(nil) {
					if *op == ssa.Value(e[1]) {
						n = 1 // mentioned as a value
					}
				}
			}
		}
		next[e[0]] = append(next[e[0]], edge{e[1], n})
		widths = append(widths, n)
	}
	slices.Sort(widths)
	widths = slices.Compact(widths)
	return next, widths
}

// within reports, for each function of from (its name with every other character than letters, digits and _ as a dot, or a suffix
// of it) that the root reaches, whether it reaches one of hit along the edges that were followed for the root. A path is as good
// as its least precise call: the path printed is one whose widest call has as few callees as possible, and that number is printed.
func (a *analysis) within(root string, from []string, hit []*ssa.Function) {
	next, widths := a.followed()
	var out []string
	for f := range a.last.reached {
		n := dotted(f.String())
		for _, x := range from {
			if n != x && !strings.HasSuffix(n, "."+x) {
				continue
			}
			s := fmt.Sprintf("%s: from %s (%s): none", root, x, f)
		width:
			for _, most := range widths {
				parent := map[*ssa.Function]*ssa.Function{f: nil}
				for work := []*ssa.Function{f}; len(work) > 0; work = work[1:] {
					for _, g := range next[work[0]] {
						if _, ok := parent[g.to]; !ok && g.width <= most {
							parent[g.to] = work[0]
							work = append(work, g.to)
						}
					}
				}
				for _, h := range hit {
					if _, ok := parent[h]; ok {
						s = fmt.Sprintf("%s: from %s (%s): reaches one, by calls of at most %d callees:\n    %s", root, x, f, most, strings.Join(chain(parent, h), "\n    > "))
						break width
					}
				}
			}
			out = append(out, s)
		}
	}
	sort.Strings(out)
	for _, l := range out {
		fmt.Println(l)
	}
}

func dotted(s string) string {
	s = strings.Map(func(r rune) rune {
		if r == '_' || '0' <= r && r <= '9' || 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' {
			return r
		}
		return '.'
	}, s)
	return strings.Trim(strings.ReplaceAll(strings.ReplaceAll(s, "..", "."), "..", "."), ".")
}

func chain(parent map[*ssa.Function]*ssa.Function, f *ssa.Function) (p []string) {
	for ; f != nil; f = parent[f] {
		p = append([]string{f.String()}, p...)
	}
	return p
}

func (a *analysis) edgesOf(f *ssa.Function) map[ssa.CallInstruction][]*callgraph.Edge {
	if m, ok := a.edges[f]; ok {
		return m
	}
	m := map[ssa.CallInstruction][]*callgraph.Edge{}
	if n := a.graph.Nodes[f]; n != nil {
		for _, e := range n.Out {
			m[e.Site] = append(m[e.Site], e)
		}
	}
	a.edges[f] = m
	return m
}

func inRuntime(f *ssa.Function) bool {
	return f.Pkg != nil && (f.Pkg.Pkg.Path() == "runtime" || strings.HasPrefix(f.Pkg.Pkg.Path(), "internal/runtime/"))
}

// initialize computes what the package initializers make and leave running.
func (a *analysis) initialize() {
	rt := newWorld()
	for f := range a.fns {
		if inRuntime(f) {
			for _, b := range f.Blocks {
				for _, in := range b.Instrs {
					rt.see(in, nil, nil)
				}
			}
		}
	}
	var seeds []*ssa.Function
	for _, p := range a.prog.AllPackages() {
		if f := p.Func("init"); f != nil {
			seeds = append(seeds, f)
		}
	}
	a.homes = a.findHomes()
	parent, _, w := a.reachWhole(seeds, rt)
	ev := a.newEval(rt, w, parent)
	a.inits = parent
	for f := range parent {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				for _, op := range in.Operands(nil) {
					if g, ok := (*op).(*ssa.Function); ok && slices.Contains(split(why), g.String()) {
						fmt.Printf("initializers: %s: in %s, reached by\n    %s\n", g, f, strings.Join(chain(parent, f), "\n    > "))
					}
				}
			}
		}
		if slices.Contains(split(why), f.String()) {
			fmt.Printf("initializers: reached by\n    %s\n", strings.Join(chain(parent, f), "\n    > "))
		}
	}
	left := map[*ssa.Function]bool{}
	for f := range parent {
		edges := a.edgesOf(f)
		for _, b := range f.Blocks {
			if !ev.flow(f).in[b.Index] {
				continue
			}
			for _, in := range b.Instrs {
				c, ok := in.(ssa.CallInstruction)
				if !ok {
					continue
				}
				if _, ok := in.(*ssa.Go); ok {
					for _, e := range edges[c] {
						if _, ok := parent[e.Callee.Func]; ok {
							left[e.Callee.Func] = true
						}
					}
				}
				if g := c.Common().StaticCallee(); g != nil && (g.String() == "runtime.SetFinalizer" || strings.HasPrefix(g.String(), "runtime.AddCleanup")) {
					for _, x := range c.Common().Args {
						for {
							if m, ok := x.(*ssa.MakeInterface); ok {
								x = m.X
							} else {
								break
							}
						}
						if m, ok := x.(*ssa.MakeClosure); ok {
							x = m.Fn
						}
						if h, ok := x.(*ssa.Function); ok {
							left[h] = true
						}
					}
				}
			}
		}
	}
	for f := range rt.avail {
		w.avail[f] = true
	}
	for _, t := range rt.made.Keys() {
		w.made.Set(t, true)
	}
	a.base = w
	for f := range left {
		a.left = append(a.left, f)
	}
	sort.Slice(a.left, func(i, j int) bool { return a.left[i].String() < a.left[j].String() })
	fmt.Printf("whole program: the initializers reach %d functions, mention %d as values, make %d types; left running or registered:\n", len(parent), len(w.avail), w.made.Len())
	for _, f := range a.left {
		fmt.Println("   ", f)
	}
}

// entry: is f given only data (no function, interface, channel, pointer)? Adds the types it is given to seen.
func entry(f *ssa.Function, seen map[types.Type]bool) error {
	var data func(t types.Type) bool
	data = func(t types.Type) bool {
		if seen[t] {
			return true
		}
		seen[t] = true
		switch u := t.Underlying().(type) {
		case *types.Basic:
			return u.Kind() != types.UnsafePointer
		case *types.Slice:
			return data(u.Elem())
		case *types.Array:
			return data(u.Elem())
		case *types.Map:
			return data(u.Key()) && data(u.Elem())
		case *types.Struct:
			for i := 0; i < u.NumFields(); i++ {
				if !data(u.Field(i).Type()) {
					return false
				}
			}
			return true
		}
		return false
	}
	for _, p := range f.Params {
		if !data(p.Type()) {
			return fmt.Errorf("%s is no entry point: its parameter %s is a %s", f, p.Name(), p.Type())
		}
	}
	if len(f.FreeVars) > 0 {
		return fmt.Errorf("%s is a closure", f)
	}
	return nil
}
