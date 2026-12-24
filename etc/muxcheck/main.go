// muxcheck checks, on typed syntax trees, that no package of a program's import closure serves http.DefaultServeMux.
//
// net/http reads DefaultServeMux in one place besides its own Handle/HandleFunc: serverHandler.ServeHTTP, when the server's
// Handler is nil. So the program serves it only if some code
//   - names http.DefaultServeMux;
//   - passes http.Serve, ServeTLS, ListenAndServe or ListenAndServeTLS a handler that may be nil, or uses one of them as a value;
//   - makes an http.Server whose Handler may be nil, or assigns Handler such a value;
//   - names go-restful's DefaultContainer, whose mux is the default one;
//   - calls golang.org/x/net/http2's Server.ServeConn, which has the same fallback.
//
// Each such place is reported, unless `expected` lists it. A handler "may be nil" unless its static type is concrete, or it is
// a local variable or a call (of a function, or of an interface's method: every implementation in the closure) whose every value
// or result is so. Not seen: reflection, go:linkname, assembly.
//
// usage: muxcheck [-v] DIR PKG...   (DIR: a directory of the main module; exits 1 on an unexpected place)
package main

import (
	"flag"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
)

// expected lists the places that do not serve the mux, with why. A place of another kind or package fails the check.
var expected = []struct{ kind, pkg, why string }{
	{"MUX", "net/http", "its definition, Handle/HandleFunc, and serverHandler.ServeHTTP's fallback for a nil Handler, which the other checks exclude"},
	{"SERVER", "net/http", "the handler is a parameter of http.Serve and the like, whose calls are checked"},
	{"MUX", "golang.org/x/net/http2", "Server.ServeConn's fallback; a call of ServeConn is reported, and there is none"},
	{"SERVER", "golang.org/x/net/http2", "in Server.ServeConn, as above"},
	{"MUX", "golang.org/x/net/trace", "its init looks its own pattern up, to refuse a second registration; it serves nothing"},
	{"MUX", restful, "its DefaultContainer (which serves nothing itself) and a comparison; a use of DefaultContainer elsewhere is reported"},
	{"REGISTER", "expvar", "adds to the mux"},
	{"REGISTER", "net/http/pprof", "adds to the mux"},
	{"REGISTER", "golang.org/x/net/trace", "adds to the mux"},
}

const restful = "github.com/emicklei/go-restful/v3"

var verbose = flag.Bool("v", false, "print the expected places too")

var serveFns = map[string]int{"Serve": 1, "ServeTLS": 1, "ListenAndServe": 1, "ListenAndServeTLS": 3}

func isNil(info *types.Info, e ast.Expr) bool { tv, ok := info.Types[e]; return ok && tv.IsNil() }

func httpObj(o types.Object) bool { return o != nil && o.Pkg() != nil && o.Pkg().Path() == "net/http" }

func isServer(t types.Type) bool {
	if p, ok := t.(*types.Pointer); ok {
		t = p.Elem()
	}
	n, ok := types.Unalias(t).(*types.Named)
	return ok && httpObj(n.Obj()) && n.Obj().Name() == "Server"
}

func main() {
	flag.Parse()
	cfg := &packages.Config{Dir: flag.Arg(0), Mode: packages.NeedName | packages.NeedFiles | packages.NeedSyntax | packages.NeedTypes |
		packages.NeedTypesInfo | packages.NeedImports | packages.NeedDeps | packages.NeedCompiledGoFiles,
		Env: append(os.Environ(), "CGO_ENABLED=0", "GOWORK=off")}
	roots, err := packages.Load(cfg, flag.Args()[1:]...)
	if err != nil {
		panic(err)
	}
	var out []string
	n, nh, errs := 0, 0, 0
	type fn struct {
		p *packages.Package
		d *ast.FuncDecl
	}
	funcs := map[string]fn{}             // by full name: the packages are loaded once, but generic origins are not needed
	byName := map[string][]*types.Func{} // methods, by name
	packages.Visit(roots, nil, func(p *packages.Package) {
		for _, f := range p.Syntax {
			for _, d := range f.Decls {
				if d, ok := d.(*ast.FuncDecl); ok {
					if o, ok := p.TypesInfo.Defs[d.Name].(*types.Func); ok {
						funcs[o.FullName()] = fn{p, d}
						if d.Recv != nil {
							byName[o.Name()] = append(byName[o.Name()], o)
						}
					}
				}
			}
		}
	})
	// surely says whether e, of static type http.Handler, is never the nil interface; why explains a "no".
	var surely func(p *packages.Package, scope ast.Node, e ast.Expr, depth int) (bool, string)
	returns := func(f fn, depth int) (bool, string) {
		if f.d.Body == nil {
			return false, "no body"
		}
		good, why := true, ""
		ast.Inspect(f.d.Body, func(nd ast.Node) bool {
			switch x := nd.(type) {
			case *ast.FuncLit:
				return false
			case *ast.ReturnStmt:
				if len(x.Results) == 0 {
					good, why = false, "naked return"
				} else if g, w := surely(f.p, f.d, x.Results[0], depth+1); !g {
					good, why = false, w
				}
			}
			return true
		})
		return good, why
	}
	surely = func(p *packages.Package, scope ast.Node, e ast.Expr, depth int) (bool, string) {
		e = ast.Unparen(e)
		if depth > 12 {
			return false, "too deep"
		}
		if isNil(p.TypesInfo, e) {
			return false, "nil"
		}
		// a value of a concrete type, converted to http.Handler, is not the nil interface (even a nil *ServeMux)
		if t := p.TypesInfo.TypeOf(e); t != nil && !types.IsInterface(t) {
			return true, ""
		}
		switch x := e.(type) {
		case *ast.CallExpr:
			if p.TypesInfo.Types[x.Fun].IsType() {
				return surely(p, scope, x.Args[0], depth+1)
			}
			var id *ast.Ident
			switch f := ast.Unparen(x.Fun).(type) {
			case *ast.Ident:
				id = f
			case *ast.SelectorExpr:
				id = f.Sel
			}
			if id == nil {
				return false, "call of " + types.ExprString(x.Fun)
			}
			o, ok := p.TypesInfo.Uses[id].(*types.Func)
			if !ok {
				return false, "call of a function value " + types.ExprString(x.Fun)
			}
			if r := o.Signature().Recv(); r != nil && types.IsInterface(r.Type()) {
				i, _ := r.Type().Underlying().(*types.Interface)
				any := false
				for _, m := range byName[o.Name()] {
					if types.Implements(m.Signature().Recv().Type(), i) {
						any = true
						if g, w := returns(funcs[m.FullName()], depth+1); !g {
							return false, m.FullName() + ": " + w
						}
					}
				}
				if !any {
					return false, "no method implements " + o.FullName()
				}
				return true, ""
			}
			f, ok := funcs[o.FullName()]
			if !ok {
				return false, "no source of " + o.FullName()
			}
			return returns(f, depth+1)
		case *ast.Ident:
			o, ok := p.TypesInfo.Uses[x].(*types.Var)
			if !ok || scope == nil || o.Pos() < scope.Pos() || o.Pos() > scope.End() {
				return false, "variable " + x.Name
			}
			// a local variable: every assignment to it in the function; never by address
			n, good, why := 0, true, ""
			ast.Inspect(scope, func(nd ast.Node) bool {
				switch y := nd.(type) {
				case *ast.UnaryExpr:
					if i, ok := y.X.(*ast.Ident); ok && y.Op == token.AND && p.TypesInfo.Uses[i] == o {
						good, why = false, "address of "+x.Name
					}
				case *ast.AssignStmt:
					for k, l := range y.Lhs {
						if i, ok := l.(*ast.Ident); ok && (p.TypesInfo.Defs[i] == o || p.TypesInfo.Uses[i] == o) {
							n++
							if len(y.Lhs) != len(y.Rhs) {
								good, why = false, "tuple assignment to "+x.Name
							} else if g, w := surely(p, scope, y.Rhs[k], depth+1); !g {
								good, why = false, w
							}
						}
					}
				case *ast.ValueSpec:
					for _, i := range y.Names {
						if p.TypesInfo.Defs[i] == o {
							good, why = false, "var "+x.Name
						}
					}
				}
				return true
			})
			if n == 0 {
				return false, "parameter " + x.Name
			}
			return good, why
		}
		return false, types.ExprString(e)
	}
	packages.Visit(roots, nil, func(p *packages.Package) {
		n++
		errs += len(p.Errors)
		for _, e := range p.Errors {
			fmt.Println("LOAD ERROR", e)
		}
		if p.PkgPath == "net/http" {
			nh++
		}
		pos := func(x token.Pos, k, s string) {
			q := p.Fset.Position(x)
			out = append(out, fmt.Sprintf("%-9s %s:%d: %s [%s]", k, q.Filename, q.Line, s, p.PkgPath))
		}
		var scope ast.Node
		kind := func(_ any, e ast.Expr) string {
			if g, w := surely(p, scope, e, 0); !g {
				return types.ExprString(e) + " (may be nil: " + w + ")"
			}
			return "ok"
		}
		for _, f := range p.Syntax {
			called := map[*ast.Ident]bool{}
			ast.Inspect(f, func(nd ast.Node) bool {
				switch x := nd.(type) {
				case *ast.FuncDecl:
					scope = x
				case *ast.CallExpr:
					var id *ast.Ident
					switch fn := ast.Unparen(x.Fun).(type) {
					case *ast.SelectorExpr:
						id = fn.Sel
					case *ast.Ident:
						id = fn
					}
					if id != nil {
						o := p.TypesInfo.Uses[id]
						if fo, ok := o.(*types.Func); ok && httpObj(o) && fo.Signature().Recv() == nil {
							if i, ok := serveFns[fo.Name()]; ok {
								called[id] = true
								if k := kind(nil, x.Args[i]); k != "ok" {
									pos(x.Pos(), "SERVE", "http."+fo.Name()+" handler "+k)
								}
							}
						}
						// x/net's http2 falls back to DefaultServeMux in ServeConn, when its options name no handler
						if fo, ok := o.(*types.Func); ok && fo.FullName() == "(*golang.org/x/net/http2.Server).ServeConn" {
							pos(x.Pos(), "SERVE", "http2.Server.ServeConn")
						}
						if b, ok := o.(*types.Builtin); ok && b.Name() == "new" && isServer(p.TypesInfo.TypeOf(x)) {
							pos(x.Pos(), "SERVER", "new(http.Server)")
						}
					}
				case *ast.CompositeLit:
					if t := p.TypesInfo.TypeOf(x); t != nil && isServer(t) {
						k := "ABSENT"
						for _, el := range x.Elts {
							if kv, ok := el.(*ast.KeyValueExpr); ok && kv.Key.(*ast.Ident).Name == "Handler" {
								k = kind(nil, kv.Value)
							}
						}
						if k != "ok" {
							pos(x.Pos(), "SERVER", "http.Server literal, Handler "+k)
						}
					}
				case *ast.AssignStmt:
					for i, l := range x.Lhs {
						if s, ok := l.(*ast.SelectorExpr); ok && s.Sel.Name == "Handler" && isServer(p.TypesInfo.TypeOf(s.X)) {
							k := "multi"
							if len(x.Rhs) == len(x.Lhs) {
								k = kind(nil, x.Rhs[i])
							}
							pos(x.Pos(), "ASSIGN", "Server.Handler = "+k)
						}
					}
				}
				return true
			})
			ast.Inspect(f, func(nd ast.Node) bool {
				switch x := nd.(type) {
				case *ast.Ident:
					o := p.TypesInfo.Uses[x]
					// go-restful's DefaultContainer holds the default mux: any other package's use of it could serve the mux
					if o != nil && o.Pkg() != nil && o.Pkg().Path() == restful && p.PkgPath != restful && o.Name() == "DefaultContainer" {
						pos(x.Pos(), "MUX", "names restful.DefaultContainer")
					}
					if !httpObj(o) {
						return true
					}
					switch {
					case o.Name() == "DefaultServeMux" || o.Name() == "defaultServeMux":
						pos(x.Pos(), "MUX", "names "+o.Name())
					case serveFns[o.Name()] != 0 && !called[x]:
						if fo, ok := o.(*types.Func); ok && fo.Signature().Recv() == nil {
							pos(x.Pos(), "FUNCVAL", "http."+o.Name()+" used as a value")
						}
					case o.Name() == "Handle" || o.Name() == "HandleFunc":
						if fo, ok := o.(*types.Func); ok && fo.Signature().Recv() == nil {
							pos(x.Pos(), "REGISTER", "http."+o.Name())
						}
					}
				case *ast.ValueSpec:
					if x.Type != nil {
						if t := p.TypesInfo.TypeOf(x.Type); t != nil && isServer(t) {
							if _, ptr := t.(*types.Pointer); !ptr {
								pos(x.Pos(), "SERVER", "var of type http.Server")
							}
						}
					}
				case *ast.Field:
					if t := p.TypesInfo.TypeOf(x.Type); t != nil && isServer(t) {
						if _, ptr := t.(*types.Pointer); !ptr {
							pos(x.Pos(), "SERVER", "field or parameter of type http.Server")
						}
					}
				}
				return true
			})
		}
	})
	sort.Strings(out)
	bad := 0
	for _, s := range out {
		why := "UNEXPECTED"
		for _, e := range expected {
			if strings.HasPrefix(s, e.kind) && strings.HasSuffix(s, "["+e.pkg+"]") {
				why = e.why
			}
		}
		if why == "UNEXPECTED" {
			bad++
		}
		if why == "UNEXPECTED" || *verbose {
			fmt.Printf("%s\n    %s\n", s, why)
		}
	}
	fmt.Printf("muxcheck: %d packages, %d places, %d unexpected, %d load errors\n", n, len(out), bad, errs)
	if bad > 0 || errs > 0 || nh != 1 {
		os.Exit(1)
	}
}
