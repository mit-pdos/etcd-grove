// global-readers: which Go functions can read given package variables while they run.
//
//	global-readers -dir DIR -vars VAR,... -roots FUNC,... -controls FUNC,... PACKAGE...
//
// For each root it computes every function that may run because the root runs (forward reachability) and reports
// those that may load one of the variables, with a call path. It exits 1 if a root reaches a load, or if a
// control (a function known to read them) does not: a control that is missed means the analysis is broken.
//
// The call graph is golang.org/x/tools' VTA (go/callgraph/vta), over the program of the given packages with
// all their dependencies, standard library included. VTA propagates the types and function values that flow through
// the program's variables, fields, channels and interfaces, and so resolves interface calls and calls of function
// values (x/tools has no go/pointer any more). `go` and `defer` statements are calls. Nothing is excluded by name.
// Two rules on top:
//   - (more) a function or closure that a reached function mentions as a value counts as called. So a callback handed
//     to the runtime (time.AfterFunc, finalizers), which has no Go body to follow, is followed.
//   - (fewer) a call of a function's own func parameter (`func (s) GoAttach(f func()) { go func() { f() }() }`)
//     goes to what the reached callers pass, and not to what every caller in the program passes. The first rule
//     already follows a function written in a reached caller. If any reached caller passes something else than a
//     function, a closure, nil or its own parameter in turn, VTA's edges are used for that call. So they are if the closure that
//     calls f may have been made in a run that no reached caller started (a closure in a package variable). -plain turns
//     this rule off.
//
// A load is a use of the variable's value, directly or through its address (with -var-stores, a store to it counts too). The address is followed from where it is
// taken (&V) through conversions, parameters and results. Where it goes anywhere else (into a field, a variable, an
// interface, a closure, a function without a Go body), it is out of sight: from there on every load through a pointer of
// its type at that point counts, in every function, unless the pointer is visibly another variable's, field's or
// element's address. (flag.DurationVar converts it to *flag.durationValue and stores that in an interface: every load
// through a *flag.durationValue counts, and a conversion of one back is followed in turn.)
// A load by a function that was given the pointer as a parameter counts for the function the pointer comes from, not for
// every caller of the first: (*flag.durationValue).String calls time.Duration's String on it. The function it comes from is
// always reached too, unless the root itself is given the pointer, which counts as a load.
//
// Not seen: loads and calls made by reflection, unsafe, assembly or linkname; the reached calls to reflect's Call are
// printed. Package initializers count only if a root calls them.
//
// -carriers (carriers.go): which functions may hold a value that an address went out of sight into (a flag set's values),
// so that the loads through such a value count only there, not in every function.
//
// Other questions than -vars: names.go (-calls, -stores, -vars-of: every function that mentions a variable of a package).
//
// -whole: the roots are the program's entry points and are given only data; what the program never makes is then not entered.
// whole.go says how and under which assumptions, facts.go what -assume and -check state about fields and conditions.
// -values: calls of function values are followed by what the value can be, not by VTA (values.go). For roots that are not entry points.
// -bodies FILE: with -whole, whether code that the proof runs reads, and which trusted code it calls does (frontier.go). -options, -callers: options.go.
// -cut FUNC or 'CALLER>CALLEE': the roots are not followed there, the controls are. Every cut and assumption is printed.
package main

import (
	"flag"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"slices"
	"sort"
	"strings"

	"golang.org/x/tools/go/callgraph"
	"golang.org/x/tools/go/callgraph/cha"
	"golang.org/x/tools/go/callgraph/vta"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type analysis struct {
	prog  *ssa.Program
	fns   map[*ssa.Function]bool
	graph *callgraph.Graph
	// functions that reach does not enter
	cut map[*ssa.Function]bool
	// closure -> where it is made
	made   map[*ssa.Function][]*ssa.MakeClosure
	plain  bool
	values *values // -values
	// -whole (whole.go)
	whole     bool
	base      *world                          // what the initializers make
	inits     map[*ssa.Function]*ssa.Function // what they reach
	left      []*ssa.Function                 // what they leave running
	homes     *homes
	facts     facts
	last      *eval                               // of the last reachWhole
	mentioned map[*ssa.Function][]ssa.Instruction // names.go
	edges     map[*ssa.Function]map[ssa.CallInstruction][]*callgraph.Edge
	cutEdge   map[[2]*ssa.Function]bool // caller, callee
	impl      map[implKey]bool
	// functions that are given a variable's address as a parameter
	given map[*ssa.Function]string
	// -carriers (carriers.go)
	carrier *carrierInfo
}

func main() {
	dir := flag.String("dir", ".", "the Go module to load the packages in")
	vars := flag.String("vars", "", "comma-separated package variables, pkg/path.Name")
	roots := flag.String("roots", "", "comma-separated functions, as ssa prints them")
	controls := flag.String("controls", "", "functions that must be reported")
	tags := flag.String("tags", "", "build tags")
	except := flag.String("except", "", "functions whose loads do not count for a root (they are printed)")
	field := flag.String("field", "", "instead of -vars: an interface-typed field, pkg/path.Struct.Field (field.go)")
	calls := flag.String("calls", "", "instead of -vars, functions no root may reach (names.go)")
	stores := flag.String("stores", "", "with -calls: fields no root may write, pkg/path.Struct.Field (names.go)")
	of := flag.String("vars-of", "", "with or instead of -calls: packages; no root may reach a function that mentions one of their variables (names.go)")
	cut := flag.String("cut", "", "functions a root is not followed into (they are printed): say why in the script that names them")
	plain := flag.Bool("plain", false, "VTA's edges for calls of func parameters")
	flag.BoolVar(&wholeProgram, "whole", false, "the roots and controls are entry points of the program (whole.go)")
	flag.BoolVar(&list, "list", false, "with -vars: print every function of the program that may load a variable, reached or not")
	froms := flag.String("from", "", "with -whole: functions (dotted names or suffixes); print which of them reach a load or a mention, along what a root reaches, and how precise the path is")
	flag.StringVar(&bodiesFile, "bodies", "", "with -whole and -calls or -vars-of: the functions with a translated body (frontier.go); fail only if one of them is among those looked for")
	opts := flag.String("options", "", "with -whole: pkg/path.Struct.Field=FUNC, every Struct made has a result of FUNC in Field (options.go)")
	only := flag.String("callers", "", "with -whole: FUNC=CALLER, only CALLER calls FUNC (options.go)")
	assume := flag.String("assume", "", "with -whole: facts taken for granted by the roots and the controls (facts.go): say why in the script")
	check := flag.String("check", "", "with -whole: fields that may never be set, checked for each root and then used (facts.go)")
	flag.BoolVar(&varStores, "var-stores", false, "with -vars: a store to a variable, directly or through its address, counts as a load does")
	carriers := flag.String("carriers", "", "with -vars: types, pkg/path.Name or *pkg/path.Name, whose values no root may hold (carriers.go)")
	entries := flag.String("entries", "", "with -carriers: functions the program starts in, besides inits and main.main (carriers.go)")
	entryCut := flag.String("entry-cut", "", "with -entries: call edges 'CALLER>CALLEE' the program never takes (carriers.go): say why in the script")
	typeOnly := flag.String("type-only", "", "with -carriers: functions assumed to keep only the dynamic type of an interface argument (carriers.go)")
	flag.BoolVar(&byValues, "values", false, "not with -whole: a call of a function value enters only what the value can be (values.go)")
	flag.StringVar(&why, "why", "", "with -whole: functions; print how the initializers and the roots reach them, and how the initializers reach a function that mentions them")
	flag.Parse()
	optionList, callerList = split(*opts), split(*only)
	carrierNames, typeOnlyNames = split(*carriers), split(*typeOnly)
	entryNames, entryCuts = split(*entries), split(*entryCut)
	assumed, checked = split(*assume), split(*check)
	from = split(*froms)
	cfg := &packages.Config{Mode: packages.LoadAllSyntax, Dir: *dir, BuildFlags: []string{"-tags=" + *tags}}
	pkgs, err := packages.Load(cfg, flag.Args()...)
	if err != nil {
		fmt.Println(err)
		os.Exit(2)
	}
	if n := packages.PrintErrors(pkgs); n > 0 {
		fmt.Println("package errors:", n)
		os.Exit(2)
	}
	os.Exit(run(pkgs, split(*vars), split(*roots), split(*controls), *plain, *field, split(*except), split(*calls), split(*stores), split(*cut), split(*of)))
}

// -whole, -assume, -check
var wholeProgram bool
var varStores bool
var assumed, checked []string
var why string
var from []string
var bodiesFile string
var optionList, callerList []string

// -list, -values
var list, byValues bool

func split(s string) []string {
	if s == "" {
		return nil
	}
	return strings.Split(s, ",")
}

func run(pkgs []*packages.Package, vars, roots, controls []string, plain bool, field string, except []string, names ...[]string) int {
	prog, _ := ssautil.AllPackages(pkgs, ssa.InstantiateGenerics)
	prog.Build()
	a := &analysis{prog: prog, fns: ssautil.AllFunctions(prog), made: map[*ssa.Function][]*ssa.MakeClosure{}, plain: plain, whole: wholeProgram,
		edges: map[*ssa.Function]map[ssa.CallInstruction][]*callgraph.Edge{}}
	a.graph = vta.CallGraph(a.fns, cha.CallGraph(prog))
	byName := map[string]*ssa.Function{}
	for f := range a.fns {
		byName[f.String()] = f
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				if m, ok := in.(*ssa.MakeClosure); ok {
					g := m.Fn.(*ssa.Function)
					a.made[g] = append(a.made[g], m)
				}
			}
		}
	}
	fmt.Printf("program: %d functions; func parameters: %s\n", len(a.fns), map[bool]string{true: "VTA only", false: "by caller"}[plain])
	if a.whole {
		for _, n := range slices.Concat(roots, controls) {
			if f := byName[n]; f != nil {
				if err := entry(f, map[types.Type]bool{}); err != nil {
					fmt.Println(err)
					return 2
				}
			}
		}
		if !a.parseFacts(byName, assumed, checked) {
			return 2
		}
		if !a.parseOptions(byName, optionList, callerList) {
			return 2
		}
		a.initialize()
	}
	if field != "" {
		return a.runFields(byName, field, roots, controls)
	}
	names = append(names, make([][]string, 4)...)[:4] // calls, stores, cut, vars-of
	if len(names[0])+len(names[1])+len(names[3]) > 0 {
		return a.runNames(byName, names[0], names[1], roots, controls, except, names[2], names[3])
	}
	status := 0
	if len(carrierNames) > 0 {
		c, ok := a.setupCarriers()
		if !ok {
			return 2
		}
		fns, ok := a.entries(byName) // before a.carrier is set: nothing pruned
		if !ok {
			return 2
		}
		if !a.leaks(c, fns) {
			status = 1
		}
		a.carrier = c
		a.holders(c)
	}
	reads, ok := a.readers(vars)
	if !ok {
		return 2
	}
	if a.carrier != nil {
		for f, w := range a.carrier.holders {
			reads[f] += w
		}
	}
	if list {
		var all []string
		for f, what := range reads {
			all = append(all, fmt.Sprintf("    %s: %s", f, what))
		}
		sort.Strings(all)
		fmt.Printf("%d functions of the program may load a variable:\n%s\n", len(all), strings.Join(all, "\n"))
	}
	cut := names[2]
	for i, names := range [][]string{roots, controls} {
		if !a.setCuts(byName, cut, i == 0) {
			return 2
		}
		for _, n := range names {
			f := byName[n]
			if f == nil || f.Blocks == nil {
				fmt.Printf("%s: no such function with a body\n", n)
				status = 2
				continue
			}
			parent, refl := a.reach(f)
			if w := a.given[f]; w != "" {
				reads[f] += w + "; "
			}
			var hit []*ssa.Function
			for g := range parent {
				if reads[g] != "" && i == 0 && slices.Contains(except, g.String()) {
					fmt.Printf("%s: excepted: %s %s\n", n, g, reads[g])
				} else if reads[g] != "" {
					hit = append(hit, g)
				}
			}
			sort.Slice(hit, func(i, j int) bool { return hit[i].String() < hit[j].String() })
			fmt.Printf("%s %s: reaches %d functions, %d of them may load a variable\n", []string{"root", "control"}[i], n, len(parent), len(hit))
			for _, g := range hit {
				var p []string
				for h := g; h != nil; h = parent[h] {
					p = append([]string{h.String()}, p...)
				}
				fmt.Printf("    %s\n        %s\n", reads[g], strings.Join(p, "\n        > "))
			}
			for _, r := range refl {
				fmt.Printf("    note: reflect call in %s\n", r)
			}
			if a.whole && i == 0 && len(from) > 0 {
				a.within(n, from, hit)
			}
			if i == 0 && len(hit) > 0 || i == 1 && len(hit) == 0 {
				status = max(status, 1)
			}
		}
	}
	fmt.Println(map[int]string{0: "OK: no root reaches a load; every control does", 1: "FAILED", 2: "ERROR"}[status])
	return status
}

// readers maps each function that may load one of vars to a description of where.
func (a *analysis) readers(vars []string) (map[*ssa.Function]string, bool) {
	globals := map[ssa.Value]string{}
	for _, v := range vars {
		i := strings.LastIndex(v, ".")
		p := a.prog.ImportedPackage(v[:i])
		if p == nil || p.Var(v[i+1:]) == nil {
			fmt.Println("no such variable:", v)
			return nil, false
		}
		globals[p.Var(v[i+1:])] = v
	}
	reads := map[*ssa.Function]string{}
	note := func(f *ssa.Function, in ssa.Instruction, what string) {
		reads[f] += fmt.Sprintf("%s at %s; ", what, a.prog.Fset.Position(in.Pos()))
	}
	hidden := map[string]string{} // pointer type -> where one goes out of sight
	type key struct {
		v      ssa.Value
		origin *ssa.Function
	}
	followed := map[key]bool{}
	given := map[*ssa.Function]string{}
	var follow func(origin *ssa.Function, in ssa.Instruction, v ssa.Value, name string)
	followAll := func(origin *ssa.Function, v ssa.Value, name string) {
		if followed[key{v, origin}] {
			return
		}
		followed[key{v, origin}] = true
		for _, in := range *v.Referrers() {
			follow(origin, in, v, name)
		}
	}
	follow = func(origin *ssa.Function, in ssa.Instruction, v ssa.Value, name string) {
		f := in.Parent()
		hide := func() {
			if t := v.Type().String(); hidden[t] == "" {
				hidden[t] = fmt.Sprintf("%s at %s", f, a.prog.Fset.Position(in.Pos()))
			}
		}
		switch in := in.(type) {
		case *ssa.UnOp:
			if in.Op != token.MUL {
				hide()
				return
			}
			if f != origin {
				name += " (in " + f.String() + ")"
			}
			note(origin, in, "loads "+name)
		case *ssa.Store:
			if in.Val == v {
				hide()
			} else if varStores {
				if f != origin {
					name += " (in " + f.String() + ")"
				}
				note(origin, in, "stores "+name)
			}
		case *ssa.DebugRef:
		case *ssa.BinOp: // a comparison of the pointer
		case *ssa.ChangeType:
			followAll(origin, in, name)
		case *ssa.Phi:
			followAll(origin, in, name)
		case *ssa.Return:
			n := a.graph.Nodes[f]
			if n == nil || len(in.Results) != 1 {
				hide()
				return
			}
			for _, e := range n.In {
				if c, ok := e.Site.(*ssa.Call); ok {
					followAll(c.Parent(), c, name)
				} else {
					hide()
				}
			}
		case ssa.CallInstruction:
			c := in.Common()
			g := c.StaticCallee()
			if c.Value == v || g == nil || g.Blocks == nil {
				hide()
				return
			}
			for i, x := range c.Args {
				if x == v {
					given[g] = "is given the address of " + name
					followAll(origin, g.Params[i], name)
				}
			}
		default:
			hide()
		}
	}
	for f := range a.fns {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				for _, op := range in.Operands(nil) {
					if name, ok := globals[*op]; ok {
						if s, ok := in.(*ssa.Store); !ok || s.Val == *op {
							if u, ok := in.(*ssa.UnOp); !ok || u.Op != token.MUL {
								fmt.Printf("the address of %s is taken in %s at %s\n", name, f, a.prog.Fset.Position(in.Pos()))
							}
						}
						follow(f, in, *op, name)
					}
				}
			}
		}
	}
	for n := -1; n != len(hidden); {
		n = len(hidden)
		for f := range a.fns {
			for _, b := range f.Blocks {
				for _, in := range b.Instrs {
					if c, ok := in.(*ssa.ChangeType); ok && hidden[c.X.Type().String()] != "" {
						followAll(f, c, "through a "+c.X.Type().String())
					}
				}
			}
		}
	}
	var ts []string
	for t, w := range hidden {
		ts = append(ts, fmt.Sprintf("a %s goes out of sight in %s: every load through one counts", t, w))
	}
	sort.Strings(ts)
	for _, t := range ts {
		fmt.Println(t)
	}
	for f := range a.fns {
		for _, b := range f.Blocks {
			for _, in := range b.Instrs {
				u, ok := in.(*ssa.UnOp)
				what := "loads"
				var x ssa.Value
				if ok && u.Op == token.MUL {
					x = u.X
				} else if st, isStore := in.(*ssa.Store); isStore && varStores {
					x, what = st.Addr, "stores"
				}
				if x == nil || hidden[x.Type().String()] == "" {
					continue
				}
				switch x.(type) {
				case *ssa.Global, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Alloc:
					continue
				case *ssa.FreeVar:
					if _, isCell := a.cell(x); isCell {
						continue
					}
				}
				note(f, in, what+" through a "+x.Type().String())
			}
		}
	}
	a.given = given
	return reads, true
}

// reach is every function that may run because root does, each with the one it was first reached from.
func (a *analysis) reach(root *ssa.Function) (map[*ssa.Function]*ssa.Function, []string) {
	if a.whole {
		parent, refl, w := a.reachWhole(append([]*ssa.Function{root}, a.left...), a.base)
		a.reportFacts(root.String(), w)
		for _, n := range split(why) {
			for f := range parent {
				if f.String() == n {
					fmt.Printf("%s: %s: reached by\n    %s\n", root, n, strings.Join(chain(parent, f), "\n    > "))
				}
			}
		}
		return parent, refl
	}
	return a.reachFrom([]*ssa.Function{root})
}

// reachFrom is reach from several roots at once (carriers.go's entries).
func (a *analysis) reachFrom(roots []*ssa.Function) (map[*ssa.Function]*ssa.Function, []string) {
	parent := map[*ssa.Function]*ssa.Function{}
	byValue := map[*ssa.Function]bool{} // may be called from somewhere we do not see
	for _, r := range roots {
		parent[r], byValue[r] = nil, true
	}
	refl := map[string]bool{}
	var x *values
	if byValues {
		if len(roots) != 1 {
			panic("-values follows one root at a time: not with -carriers' entries")
		}
		if a.values == nil {
			a.values = newValues(a)
		}
		x = a.values
		x.parent, x.root, x.loose = parent, roots[0], false
	}
	for changed := true; changed; {
		changed = false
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
				if _, ok := parent[g]; !ok {
					parent[g] = f
					work = append(work, g)
					changed = true
				}
			}
			for _, b := range f.Blocks {
				for _, in := range b.Instrs {
					site, isCall := in.(ssa.CallInstruction)
					for _, op := range in.Operands(nil) {
						if g, ok := (*op).(*ssa.Function); ok {
							add(g)
							if !(isCall && op == &site.Common().Value) && !byValue[g] {
								if _, isMake := in.(*ssa.MakeClosure); !isMake {
									byValue[g] = true
									changed = true
								}
							}
						}
					}
				}
			}
			n := a.graph.Nodes[f]
			if x != nil {
				for _, b := range f.Blocks {
					for _, in := range b.Instrs {
						x.given(in, add)
					}
				}
				was := x.loose
				x.calls(f, add)
				changed = changed || x.loose != was
			}
			if n == nil {
				continue
			}
			for _, e := range n.Out {
				if x != nil && e.Site != nil && !e.Site.Common().IsInvoke() && e.Site.Common().StaticCallee() == nil {
					continue
				}
				if e.Site != nil && !a.plain && !e.Site.Common().IsInvoke() && e.Site.Common().StaticCallee() == nil &&
					a.passed(e.Site.Common().Value, parent, byValue, map[passKey]bool{}) {
					continue
				}
				if a.carrier.pruned(e) {
					continue
				}
				if s := e.Callee.Func.String(); s == "(reflect.Value).Call" || s == "(reflect.Value).CallSlice" {
					refl[f.String()] = true
				}
				add(e.Callee.Func)
			}
		}
	}
	var rs []string
	for r := range refl {
		rs = append(rs, r)
	}
	sort.Strings(rs)
	return parent, rs
}

// passed: every function value v can be is mentioned in a reached function, as far as the reached callers go: v is a
// function, a closure or nil, or a parameter for which all reached callers pass such a value. What a closure has captured may come
// from a run of the function around it that the root did not start: see captured.
func (a *analysis) passed(v ssa.Value, parent map[*ssa.Function]*ssa.Function, byValue map[*ssa.Function]bool, seen map[passKey]bool) bool {
	return a.passedIn(v, false, parent, byValue, seen)
}

type passKey struct {
	v        ssa.Value
	captured bool
}

// elsewhere: may f have run though the root does not reach it? With -whole, only if the initializers do.
func (a *analysis) elsewhere(f *ssa.Function, parent map[*ssa.Function]*ssa.Function) bool {
	if a.whole {
		_, ok := a.inits[f]
		return ok
	}
	_, ok := parent[f]
	return !ok
}

// here: the closure is only called, by the function that makes it, and so runs only in a frame of that function that the root started.
func here(m *ssa.MakeClosure) bool {
	for _, r := range *m.Referrers() {
		c, ok := r.(ssa.CallInstruction)
		if !ok || c.Common().Value != m || slices.Contains(c.Common().Args, ssa.Value(m)) {
			return false
		}
	}
	return true
}

func (a *analysis) here(f *ssa.Function) bool {
	for _, m := range a.made[f] {
		if !here(m) {
			return false
		}
	}
	return true
}

// captured: v belongs to a function whose frame a closure keeps, so that every caller that may have run counts, not only the
// reached ones.
func (a *analysis) passedIn(v ssa.Value, captured bool, parent map[*ssa.Function]*ssa.Function, byValue map[*ssa.Function]bool, seen map[passKey]bool) bool {
	if seen[passKey{v, captured}] {
		return true
	}
	seen[passKey{v, captured}] = true
	all := func(vs []ssa.Value, captured bool) bool {
		for _, w := range vs {
			if !a.passedIn(w, captured, parent, byValue, seen) {
				return false
			}
		}
		return true
	}
	// is f, or a function around it, a closure that code the root does not reach may have made and left to be called?
	foreign := func(f *ssa.Function) bool {
		for ; f != nil; f = f.Parent() {
			for _, m := range a.made[f] {
				if !here(m) && a.elsewhere(m.Parent(), parent) {
					return true
				}
			}
		}
		return false
	}
	switch v := v.(type) {
	case *ssa.Function, *ssa.MakeClosure, *ssa.Const:
		return true
	case *ssa.ChangeType:
		return a.passedIn(v.X, captured, parent, byValue, seen)
	case *ssa.Phi:
		return all(v.Edges, captured)
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return false
		}
		_, free := v.X.(*ssa.FreeVar)
		if free && foreign(v.X.Parent()) {
			return false
		}
		vals, ok := a.cell(v.X)
		return ok && all(vals, captured || free && !a.here(v.X.Parent()))
	case *ssa.FreeVar:
		vals, ok := a.bound(v)
		return ok && !foreign(v.Parent()) && all(vals, captured || !a.here(v.Parent()))
	case *ssa.Parameter:
		f := v.Parent()
		n := a.graph.Nodes[f]
		if byValue[f] || n == nil || len(a.made[f]) > 0 {
			return false
		}
		k := slices.Index(f.Params, v)
		callers := 0
		for _, e := range n.In {
			if _, ok := parent[e.Caller.Func]; !ok {
				if captured && a.elsewhere(e.Caller.Func, parent) {
					return false
				}
				continue
			}
			if e.Site == nil || e.Site.Common().StaticCallee() != f || k >= len(e.Site.Common().Args) {
				return false
			}
			callers++
			if !a.passedIn(e.Site.Common().Args[k], captured, parent, byValue, seen) {
				return false
			}
		}
		return callers > 0
	}
	return false
}

// bound is what a closure's free variable is bound to where the closure is made.
func (a *analysis) bound(v *ssa.FreeVar) ([]ssa.Value, bool) {
	f := v.Parent()
	var out []ssa.Value
	for i, w := range f.FreeVars {
		if w == v {
			for _, m := range a.made[f] {
				out = append(out, m.Bindings[i])
			}
		}
	}
	return out, len(out) > 0
}

// cell: addr is a local variable whose address goes nowhere but to closures; the values stored in it.
func (a *analysis) cell(addr ssa.Value) ([]ssa.Value, bool) {
	var allocs []*ssa.Alloc
	seen := map[ssa.Value]bool{}
	var up func(v ssa.Value) bool
	up = func(v ssa.Value) bool {
		if seen[v] {
			return true
		}
		seen[v] = true
		switch v := v.(type) {
		case *ssa.Alloc:
			allocs = append(allocs, v)
			return true
		case *ssa.FreeVar:
			bs, ok := a.bound(v)
			for _, b := range bs {
				ok = ok && up(b)
			}
			return ok
		}
		return false
	}
	if !up(addr) {
		return nil, false
	}
	var vals []ssa.Value
	down := map[ssa.Value]bool{}
	var uses func(v ssa.Value) bool
	uses = func(v ssa.Value) bool {
		if down[v] {
			return true
		}
		down[v] = true
		for _, in := range *v.Referrers() {
			switch in := in.(type) {
			case *ssa.Store:
				if in.Val == v {
					return false
				}
				vals = append(vals, in.Val)
			case *ssa.UnOp, *ssa.DebugRef:
			case *ssa.MakeClosure:
				for i, b := range in.Bindings {
					if b == v && !uses(in.Fn.(*ssa.Function).FreeVars[i]) {
						return false
					}
				}
			default:
				return false
			}
		}
		return true
	}
	for _, al := range allocs {
		if !uses(al) {
			return nil, false
		}
	}
	return vals, true
}
