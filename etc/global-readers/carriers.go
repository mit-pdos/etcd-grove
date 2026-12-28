package main

import (
	"fmt"
	"go/token"
	"go/types"
	"sort"
	"strings"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// -carriers TYPE,...: who may hold a value of one of these types, or of a type that contains one?
//
// The question it settles: a variable's address went out of sight into a value of a seed type (flag.DurationVar keeps
// &rafthttp.ConnReadTimeout as a *flag.durationValue, behind a flag.Value, in a *flag.Flag of a *flag.FlagSet). Can a root
// get hold of that value, and so load or store the variable through it (`String` through fmt, `Set`)? -vars alone cannot
// tell: once the address is in an interface, it counts every load through a *flag.durationValue in every function, and
// fmt's call of `String` on a fmt.Stringer reaches (*flag.durationValue).String from everything that formats anything.
//
// The carrier types: the seeds and the interfaces listed with them (-carriers '*flag.durationValue,flag.Value'), closed under
// containment: a named type whose underlying type is a carrier, a pointer, slice, array or channel of a carrier, a map with a
// carrier key or element, a struct with a carrier field, a tuple with a carrier component. (*flag.Flag, *flag.FlagSet, and
// every struct that keeps a *flag.FlagSet, etcdmain's config included.) Interfaces are carriers only if listed, and function
// types never: a closure is followed as a function (below).
//
// Go's static typing then gives the invariant this check rests on: a value of a type that is not a carrier holds a carrier
// value that exists elsewhere only through a *leak*, an instruction whose operand is of a carrier type and whose result is not:
// a conversion to an interface that is not a carrier (MakeInterface, ChangeInterface, a TypeAssert to an interface), any
// other conversion (to unsafe.Pointer, or *flag.durationValue to *time.Duration), a carrier passed to a function without
// a Go body or to print/println; or through a closure that captured one, whose body is then a function that holds it.
// (Memory keeps the types: a location of a non-carrier type holds non-carrier values.)
//
// Step 1, over the whole program (every function of every package, not only what the roots reach): every leak is listed,
// and the check fails on any but two kinds, each printed:
//   - local: a conversion of a pointer whose every use is a load through it or a store to it (`(*time.Duration)(d).String()`
//     in (*flag.durationValue).String): the converted pointer goes nowhere;
//   - type-only: an interface conversion whose every use is as an argument of a function listed in -type-only (reflect.TypeOf,
//     whose documented result is the dynamic type alone). This is an assumption on that function, printed as one.
//
// Step 2, for each root: what it reaches (main.go's reach), with one change: an interface method call (invoke) whose receiver
// is not of a carrier type does not go to a method whose receiver is: by step 1 that interface never holds a carrier
// (fmt's p.arg.(Stringer).String() does not go to (*flag.durationValue).String). A reached function that holds a value of a
// carrier type (a parameter, a free variable, the value of an instruction, a package variable it mentions) counts as a hit,
// as a load does with -vars. Every other path to the seeds' memory is through a function that holds one: a call of a method
// of a carrier, a load of a field of one, a closure that captured one.
//
// Not seen, as with -vars: reflection that makes a value from a pointer (reflect.NewAt), unsafe pointer arithmetic, assembly,
// linkname. A value that reflect makes from a type (reflect.New, as flag.isZeroValue does) is fresh memory, not a value the
// program had.

var carrierNames, typeOnlyNames, entryNames, entryCuts []string

// how step 1 reached each function (nil: an entry)
var entryParent map[*ssa.Function]*ssa.Function

func entryPath(f *ssa.Function) string {
	if entryParent == nil {
		return ""
	}
	var p []string
	for h := f; h != nil; h = entryParent[h] {
		p = append([]string{h.String()}, p...)
	}
	return "\n        reached: " + strings.Join(p, "\n        > ")
}

// entries: what step 1 looks at, every function the program may run: those that main.go's reach (with its rule on func parameters
// unless -plain; nothing pruned) reaches from the functions in -entries, every package's `init` and every `main.main` at once,
// without the call edges of -entry-cut ('CALLER>CALLEE', each said why in the script). With no -entries, every function of the program.
func (a *analysis) entries(byName map[string]*ssa.Function) (map[*ssa.Function]bool, bool) {
	if len(entryNames) == 0 {
		return a.fns, true
	}
	cut := map[[2]*ssa.Function]bool{}
	for _, e := range entryCuts {
		i := strings.Index(e, ">")
		if i < 0 || byName[e[:i]] == nil || byName[e[i+1:]] == nil {
			fmt.Println("no such edge:", e)
			return nil, false
		}
		cut[[2]*ssa.Function{byName[e[:i]], byName[e[i+1:]]}] = true
	}
	var roots []*ssa.Function
	for _, n := range entryNames {
		if byName[n] == nil {
			fmt.Println("no such function:", n)
			return nil, false
		}
		roots = append(roots, byName[n])
	}
	for _, p := range a.prog.AllPackages() {
		if f := p.Func("init"); f != nil {
			roots = append(roots, f)
		}
		if f := p.Func("main"); f != nil && p.Pkg.Name() == "main" {
			roots = append(roots, f)
		}
	}
	saved := a.cutEdge
	a.cutEdge = cut
	entryParent, _ = a.reachFrom(roots)
	a.cutEdge = saved
	seen := map[*ssa.Function]bool{}
	for f := range entryParent {
		seen[f] = true
	}
	fmt.Printf("carriers: step 1 looks at %d functions, reached from %s, the package initializers and every main.main; cut: %s\n",
		len(seen), strings.Join(entryNames, ", "), strings.Join(entryCuts, ", "))
	return seen, true
}

type carrierInfo struct {
	k        typeutil.Map // type -> true: the carrier types met in the program
	seen     typeutil.Map // every type visited
	holders  map[*ssa.Function]string
	typeOnly map[*ssa.Function]bool
}

func (c *carrierInfo) carries(t types.Type) bool {
	v, _ := c.k.At(t).(bool)
	return v
}

// resolve "pkg/path.Name" or "*pkg/path.Name"
func (a *analysis) resolveType(n string) (types.Type, bool) {
	ptr := strings.HasPrefix(n, "*")
	n = strings.TrimPrefix(n, "*")
	i := strings.LastIndex(n, ".")
	if i < 0 {
		return nil, false
	}
	p := a.prog.ImportedPackage(n[:i])
	if p == nil || p.Type(n[i+1:]) == nil {
		return nil, false
	}
	var t types.Type = p.Type(n[i+1:]).Type()
	if ptr {
		t = types.NewPointer(t)
	}
	return t, true
}

// components: the types a value of t contains (the edges of the containment closure).
func components(t types.Type) []types.Type {
	switch t := t.(type) {
	case *types.Alias:
		return []types.Type{types.Unalias(t)}
	case *types.Named:
		return []types.Type{t.Underlying()}
	case *types.Pointer:
		return []types.Type{t.Elem()}
	case *types.Slice:
		return []types.Type{t.Elem()}
	case *types.Array:
		return []types.Type{t.Elem()}
	case *types.Chan:
		return []types.Type{t.Elem()}
	case *types.Map:
		return []types.Type{t.Key(), t.Elem()}
	case *types.Struct:
		var out []types.Type
		for i := 0; i < t.NumFields(); i++ {
			out = append(out, t.Field(i).Type())
		}
		return out
	case *types.Tuple:
		var out []types.Type
		for i := 0; i < t.Len(); i++ {
			out = append(out, t.At(i).Type())
		}
		return out
	}
	return nil
}

func (a *analysis) setupCarriers() (*carrierInfo, bool) {
	c := &carrierInfo{holders: map[*ssa.Function]string{}, typeOnly: map[*ssa.Function]bool{}}
	var seeds []types.Type
	for _, n := range carrierNames {
		t, ok := a.resolveType(n)
		if !ok {
			fmt.Println("no such type:", n)
			return nil, false
		}
		seeds = append(seeds, t)
	}
	for _, n := range typeOnlyNames {
		found := false
		for f := range a.fns {
			if f.String() == n {
				c.typeOnly[f] = true
				found = true
			}
		}
		if !found {
			fmt.Println("no such function:", n)
			return nil, false
		}
	}
	// every type of the program, and the reverse containment edges
	var users typeutil.Map // type -> []types.Type that contain it
	var visit func(t types.Type)
	visit = func(t types.Type) {
		if t == nil || c.seen.At(t) != nil {
			return
		}
		c.seen.Set(t, true)
		for _, u := range components(t) {
			l, _ := users.At(u).([]types.Type)
			users.Set(u, append(l, t))
			visit(u)
		}
	}
	for _, s := range seeds {
		visit(s)
	}
	for f := range a.fns {
		for _, p := range f.Params {
			visit(p.Type())
		}
		for _, p := range f.FreeVars {
			visit(p.Type())
		}
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				if v, ok := in.(ssa.Value); ok {
					visit(v.Type())
				}
				for _, op := range in.Operands(nil) {
					if *op != nil {
						visit((*op).Type())
					}
				}
			}
		}
	}
	work := append([]types.Type(nil), seeds...)
	for _, s := range seeds {
		c.k.Set(s, true)
	}
	for len(work) > 0 {
		t := work[0]
		work = work[1:]
		l, _ := users.At(t).([]types.Type)
		for _, u := range l {
			if _, isIface := u.Underlying().(*types.Interface); isIface {
				continue // a named interface is a carrier only if listed
			}
			if !c.carries(u) {
				c.k.Set(u, true)
				work = append(work, u)
			}
		}
	}
	var ks []string
	c.k.Iterate(func(t types.Type, _ any) {
		if _, ok := t.(*types.Named); ok {
			ks = append(ks, t.String())
		}
	})
	sort.Strings(ks)
	fmt.Printf("carriers: %d types, %d named: %s\n", c.k.Len(), len(ks), strings.Join(ks, ", "))
	return c, true
}

// leaks: step 1. It reports and returns false if there is a leak of neither allowed kind.
func (a *analysis) leaks(c *carrierInfo, fns map[*ssa.Function]bool) bool {
	ok := true
	var lines []string
	pos := func(in ssa.Instruction) string { return a.prog.Fset.Position(in.Pos()).String() }
	onlyUses := func(v ssa.Value, use func(ssa.Instruction) bool) bool {
		rs := v.Referrers()
		if rs == nil {
			return true
		}
		for _, r := range *rs {
			if _, dbg := r.(*ssa.DebugRef); !dbg && !use(r) {
				return false
			}
		}
		return true
	}
	local := func(v ssa.Value) bool {
		if _, isPtr := v.Type().Underlying().(*types.Pointer); !isPtr {
			return false
		}
		return onlyUses(v, func(r ssa.Instruction) bool {
			switch r := r.(type) {
			case *ssa.UnOp:
				return r.Op == token.MUL && r.X == v
			case *ssa.Store:
				return r.Addr == v && r.Val != v
			}
			return false
		})
	}
	typeOnly := func(v ssa.Value) bool {
		return onlyUses(v, func(r ssa.Instruction) bool {
			call, isCall := r.(ssa.CallInstruction)
			if !isCall || call.Common().Value == v || !c.typeOnly[call.Common().StaticCallee()] {
				return false
			}
			return true
		})
	}
	for f := range fns {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				var from ssa.Value
				var to types.Type
				conv := false
				switch in := in.(type) {
				case *ssa.MakeInterface:
					from, to = in.X, in.Type()
				case *ssa.ChangeInterface:
					from, to = in.X, in.Type()
				case *ssa.TypeAssert:
					if _, isIface := in.AssertedType.Underlying().(*types.Interface); isIface {
						from, to = in.X, in.AssertedType
					}
				case *ssa.Convert:
					from, to, conv = in.X, in.Type(), true
				case *ssa.ChangeType:
					from, to, conv = in.X, in.Type(), true
				case *ssa.MultiConvert:
					from, to, conv = in.X, in.Type(), true
				case ssa.CallInstruction:
					cm := in.Common()
					callee := cm.StaticCallee()
					bodyless := callee != nil && callee.Blocks == nil
					bi, isBuiltin := cm.Value.(*ssa.Builtin)
					printing := isBuiltin && (bi.Name() == "print" || bi.Name() == "println")
					if bodyless || printing {
						for _, x := range cm.Args {
							if c.carries(x.Type()) {
								lines = append(lines, fmt.Sprintf("leak: %s passed to %s, without a Go body, in %s at %s", x.Type(), cm.Value, f, pos(in)))
								ok = false
							}
						}
					}
					continue
				default:
					continue
				}
				if from == nil || !c.carries(from.Type()) || c.carries(to) {
					continue
				}
				v := in.(ssa.Value)
				what := fmt.Sprintf("%s to %s in %s at %s", from.Type(), to, f, pos(in))
				switch {
				case conv && local(v):
					lines = append(lines, "local (only loaded or stored through): "+what)
				case !conv && typeOnly(v):
					lines = append(lines, "type-only (assumed: "+strings.Join(typeOnlyNames, ", ")+" keep only the dynamic type): "+what)
				default:
					lines = append(lines, "leak: "+what+entryPath(f))
					ok = false
				}
			}
		}
	}
	sort.Strings(lines)
	for _, l := range lines {
		fmt.Println("carriers:", l)
	}
	if ok {
		fmt.Printf("carriers: no leak but the %d above of the two allowed kinds\n", len(lines))
	} else {
		fmt.Println("carriers: FAILED: a leak (above); every value of a carrier type may then be anywhere")
	}
	return ok
}

// holders: every function that holds a value of a carrier type.
func (a *analysis) holders(c *carrierInfo) {
	for f := range a.fns {
		var why []string
		note := func(v ssa.Value, where string) {
			if len(why) < 3 && c.carries(v.Type()) {
				why = append(why, fmt.Sprintf("holds a %s (%s)", v.Type(), where))
			}
		}
		for _, p := range f.Params {
			note(p, "parameter "+p.Name())
		}
		for _, p := range f.FreeVars {
			note(p, "free variable "+p.Name())
		}
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				if v, ok := in.(ssa.Value); ok {
					note(v, a.prog.Fset.Position(in.Pos()).String())
				}
				for _, op := range in.Operands(nil) {
					if g, ok := (*op).(*ssa.Global); ok {
						note(g, "package variable "+g.String())
					}
				}
			}
		}
		if len(why) > 0 {
			c.holders[f] = strings.Join(why, "; ") + "; "
		}
	}
}

// pruned: step 2's change to the call graph.
func (c *carrierInfo) pruned(e *callgraph.Edge) bool {
	if c == nil || e.Site == nil || !e.Site.Common().IsInvoke() || c.carries(e.Site.Common().Value.Type()) {
		return false
	}
	r := e.Callee.Func.Signature.Recv()
	return r != nil && c.carries(r.Type())
}
