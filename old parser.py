import re
from rich.tree import Tree
from rich import print

class Term:
    def __eq__(self, other):
        return isinstance(other, Term) and repr(self) == repr(other)

    def __hash__(self):
        return hash(repr(self))

class Variable(Term):
    def __init__(self, name):
        self.name = name
    
    def apply(self, substitution):
        return substitution.get(self.name, self)

    def __repr__(self):
        return self.name

class Constant(Term):
    def __init__(self, name):
        self.name = name
        
    def apply(self, substitution):
        return self 

    def __repr__(self):
        return self.name

class Function(Term):
    def __init__(self, name, args):
        self.name = name
        self.args = args  

    def apply(self, substitution):
        subArgs = []
        for arg in self.args:
            subArgs.append(arg.apply(substitution))
        return Function(self.name, subArgs)

    def __repr__(self):
        result = str(self.name)
        result += "("
        for index, arg in enumerate(self.args):
            if index != 0:
                result += ", "
            result += str(arg)
        result += ")"
        return result

class Literal:
    def __init__(self, predicate, args, negated=False):
        self.predicate = predicate
        self.args = args  
        self.negated = negated

    def apply(self, substitution):
        subArgs = []
        for arg in self.args:
            subArgs.append(arg.apply(substitution))
        return Literal(self.predicate, subArgs, self.negated)

    def __repr__(self):
        if self.negated:
            prefix = '~'
        else:
            prefix = ''
        result = str(prefix) + str(self.predicate)
        result += "("
        for index, arg in enumerate(self.args):
            if index != 0:
                result += ", "
            result += str(arg)
        result += ")"
        return result

    def negate(self):
        newNegated = not self.negated
        return Literal(self.predicate, self.args, newNegated)

    def __eq__(self, other):
        return (
            isinstance(other, Literal) and
            self.predicate == other.predicate and
            self.negated == other.negated and
            self.args == other.args
        )
    def __hash__(self):
        newArgs = tuple(self.args)
        return hash((self.predicate, self.negated, newArgs))

class Predicate:
    def __init__(self, name, args):
        self.name = name
        self.args = args  # list of Terms

    def apply(self, substitution):
        subArgs = []
        for arg in self.args:
            subArgs.append(arg.apply(substitution))
        return Predicate(self.name, subArgs)

    def __str__(self):
        result = str(self.name)
        result += "("
        for index, arg in enumerate(self.args):
            if index != 0:
                result += ", "
            result += str(arg)
        result += ")"
        return result

    def __eq__(self, other):
        return (
            isinstance(other, Predicate) and 
            self.name == other.name and 
            self.args == other.args
        )

    def __hash__(self):
        newArgs = tuple(self.args)
        return hash((self.name, newArgs))

class Substitution(dict):
    def __init__(self, mapping=None):
        super().__init__(mapping or {}) 

    def apply(self, term):
        if isinstance(term, Variable):
            if term.name in self:
                return self.apply(self[term.name])
            return term
        elif isinstance(term, Function):
            newArgs = []
            for arg in term.args:
                newArgs.append(self.apply(arg))
            return Function(term.name, newArgs)
        else:
            return term


def unify_literals(D):

    def occurrence_check(var_name, term):
        if isinstance(term, Variable):
            return var_name == term.name
        elif isinstance(term, Function):
            for arg in term.args:
                if occurrence_check(var_name, arg):
                    return True
            return False
        else:
            return False

    def compose(sigma1, sigma2):
        result = Substitution()

        for var, term in sigma1.items():
            result[var] = term.apply(sigma2)

        for var, term in sigma2.items():
            if var not in result:
                result[var] = term

        return result

    def unify_terms(t1, t2, theta, used_vars=None):
        if used_vars is None:
            used_vars = set()

        t1 = t1.apply(theta)
        t2 = t2.apply(theta)

        if t1 == t2:
            return theta
        elif isinstance(t1, Variable):
            if occurrence_check(t1.name, t2):  # Generate a new variable
                new_var_name = t1.name
                count = 1
                while new_var_name in used_vars:
                    new_var_name = f"{t1.name}_{count}"
                    count += 1
                used_vars.add(new_var_name)
                t1 = Variable(new_var_name)
            return compose(theta, Substitution({t1.name: t2}))
        elif isinstance(t2, Variable):
            if occurrence_check(t2.name, t1):
                new_var_name = t2.name
                count = 1
                while new_var_name in used_vars:
                    new_var_name = f"{t2.name}_{count}"
                    count += 1
                used_vars.add(new_var_name)
                t2 = Variable(new_var_name)
            return compose(theta, Substitution({t2.name: t1}))
        elif isinstance(t1, Constant) and isinstance(t2, Constant):
            if t1.name != t2.name:
                return "fail"
            return theta
        elif isinstance(t1, Function) and isinstance(t2, Function):
            if t1.name != t2.name or len(t1.args) != len(t2.args):
                return "fail"
            for arg1, arg2 in zip(t1.args, t2.args):
                theta = unify_terms(arg1, arg2, theta, used_vars)
                if theta == "fail":
                    return "fail"
            return theta
        else:
            return "fail"

    theta = Substitution()
    literals = list(D)

    positive_literals = [lit for lit in literals if not lit.negated]
    negative_literals = [lit for lit in literals if lit.negated]

    for pos_lit in positive_literals:
        for neg_lit in negative_literals:
            if pos_lit.predicate != neg_lit.predicate or len(pos_lit.args) != len(neg_lit.args):
                continue

            theta_candidate = theta
            success = True

            for arg1, arg2 in zip(pos_lit.args, neg_lit.args):
                theta_candidate = unify_terms(arg1, arg2, theta_candidate)
                if theta_candidate == "fail":
                    success = False
                    break

            if success:
                return theta_candidate

    return "fail"

def resolve_clauses(clauses, max_iterations=100):
    """
    Returns:
    - True if empty clause derived (valid)
    - False if no new clauses can be generated (failed)
    - None if exceeds max_iterations (inconclusive)
    """
    new = set()
    clause_set = []
    seen = set()
    for clause in clauses:
        fz = frozenset(clause)
        clause_set.append(fz)
        seen.add(fz)

    iterations = 0

    while True:
        iterations += 1
        if iterations > max_iterations:
            print("Resolution inconclusive: exceeded iteration limit.")
            return None  # inconclusive

        n = len(clause_set)
        for i in range(n):
            for j in range(i + 1, n):
                c1 = clause_set[i]
                c2 = clause_set[j]
                resolvents = resolve_pair(c1, c2)
                for r in resolvents:
                    if not r:
                        print("Derived empty clause, formula is valid!")
                        return True
                    if r not in seen:
                        new.add(r)
                        seen.add(r)

        if not new:
            print("Resolution failed.")
            return False

        for clause in new:
            clause_set.append(clause)
        new = set()

def resolve_pair(c1, c2):
    resolvents = []
    for lit1 in c1:
        for lit2 in c2:
            if lit1.predicate == lit2.predicate and lit1.negated != lit2.negated:
                theta = unify_literals({lit1, lit2})
                if theta != "fail":
                    # Remove the resolved literals
                    new_clause = (c1 - {lit1}) | (c2 - {lit2})
                    substituted_literals = set()
                    for l in new_clause:
                        substituted_literals.add(l.apply(theta))
                    resolved_clause = frozenset(substituted_literals)
                    resolvents.append(resolved_clause)
   #                 print(f"Generated resolvent: {resolved_clause}")
   #             else:
    #                print(f"Unification failed: {lit1} vs {lit2}")
    return resolvents



class Node:
    def __init__(self, value, children=None):
        self.value = value
        self.children = children or []

    def to_rich_tree(self):
        tree = Tree(str(self.value))
        for child in self.children:
            tree.add(child.to_rich_tree())
        return tree


class SyntaxTree:
    def __init__(self):
        self.tokens = []
        self.pos = 0
        self.root = None

    def tokenize(self, formula):
        token_pattern = r'''
            (<->|<-|->|/\\|\\/|~|          # Logical operators
            \(|\)|                          # Parentheses
            (?:A|E)\s+[a-zA-Z_][a-zA-Z0-9_]*\.| # Quantifiers with vars (e.g., A x.)
            [A-Za-z][A-Za-z0-9_]*|           # Predicate or variable
            ,)                               # Comma
        '''
        tokens = re.findall(token_pattern, formula, re.VERBOSE)
        cleaned_tokens = []
        for t in tokens:
            cleaned_tokens.append(t.strip())
        tokens = cleaned_tokens
        return tokens

    def parse(self, formula):
        self.tokens = self.tokenize(formula)
        self.pos = 0
        self.root = self._parse_expression()
        if self.pos != len(self.tokens):
            raise SyntaxError(f"Unexpected token at the end: {self.tokens[self.pos:]}")
        return self.root

    def _peek(self):
        if self.pos < len(self.tokens):
            return self.tokens[self.pos]
        else:
            return None

    def _consume(self, expected=None):
        if self.pos >= len(self.tokens):
            raise SyntaxError("Unexpected end of input")
        current = self.tokens[self.pos]
        if expected and current != expected:
            raise SyntaxError(f"Expected '{expected}', got '{current}'")
        self.pos += 1
        return current

    def _parse_expression(self):
        return self._parse_iff()

    def _parse_iff(self):
        left = self._parse_implies()
        while self._peek() == '<->':
            op = self._consume()
            right = self._parse_implies()
            left = Node(op, [left, right])
        return left

    def _parse_implies(self):
        left = self._parse_or()
        while self._peek() in ('->', '<-'):
            op = self._consume()
            right = self._parse_or()
            left = Node(op, [left, right])
        return left

    def _parse_or(self):
        left = self._parse_and()
        while self._peek() == '\\/':
            op = self._consume()
            right = self._parse_and()
            left = Node(op, [left, right])
        return left

    def _parse_and(self):
        left = self._parse_not()
        while self._peek() == '/\\':
            op = self._consume()
            right = self._parse_not()
            left = Node(op, [left, right])
        return left

    def _parse_not(self):
        if self._peek() == '~':
            op = self._consume()
            child = self._parse_not()
            return Node(op, [child])
        else:
            return self._parse_quantifier()

    def _parse_quantifier(self):
        tok = self._peek()
        if tok and (tok.startswith('A ') or tok.startswith('E ')):
            quant = self._consume()
            quantifier = quant[0]
            var = quant[2:-1].strip()
            subtree = self._parse_quantifier()
            return Node(quantifier + var, [subtree])
        else:
            return self._parse_atom()

    def _parse_atom(self):
        tok = self._peek()
        if tok == '(':
            self._consume('(')
            expr = self._parse_expression()
            self._consume(')')
            return expr
        elif tok is None:
            raise SyntaxError("Unexpected end of input")
        else:
            name = self._consume()
            if self._peek() == '(':
                self._consume('(')
                args = []
                if self._peek() != ')':
                    while True:
                        arg = self._parse_expression()
                        args.append(arg)
                        if self._peek() == ',':
                            self._consume(',')
                        else:
                            break
                self._consume(')')
                return Node(name, args)
            else:
                return Node(name)

    def eliminate_implications(self, node):
        if node.value == '->':
            a, b = node.children
            return Node('\\/', [Node('~', [self.eliminate_implications(a)]), self.eliminate_implications(b)])

        elif node.value == '<-':
            a, b = node.children
            return Node('\\/', [self.eliminate_implications(a), Node('~', [self.eliminate_implications(b)])])

        elif node.value == '<->':
            a, b = node.children
            # Convert (a <-> b) to (a -> b) /\ (b -> a)
            left_imp = Node('->', [a, b])
            right_imp = Node('->', [b, a])
            both = Node('/\\', [left_imp, right_imp])
            return self.eliminate_implications(both)

        else:
            return Node(node.value, [self.eliminate_implications(child) for child in node.children])

    def push_negation(self, node):
        if node.value == '~' and node.children:
            child = node.children[0]
            if child.value == '~' and child.children:
                return self.push_negation(child.children[0])
            elif child.value == '/\\' and len(child.children) == 2:
                left = self.push_negation(Node('~', [child.children[0]]))
                right = self.push_negation(Node('~', [child.children[1]]))
                return Node('\\/', [left, right])
            elif child.value == '\\/' and len(child.children) == 2:
                left = self.push_negation(Node('~', [child.children[0]]))
                right = self.push_negation(Node('~', [child.children[1]]))
                return Node('/\\', [left, right])
            elif child.value.startswith('A') and child.children:
                new_q = 'E' + child.value[1:]
                pushed = self.push_negation(Node('~', [child.children[0]]))
                return Node(new_q, [pushed])
            elif child.value.startswith('E') and child.children:
                new_q = 'A' + child.value[1:]
                pushed = self.push_negation(Node('~', [child.children[0]]))
                return Node(new_q, [pushed])
            else:
                return Node('~', [self.push_negation(child)])

        elif node.value in ('/\\', '\\/', '->', '<-', '<->') and node.children:
            return Node(node.value, [self.push_negation(c) for c in node.children])

        elif node.value.startswith(('A', 'E')) and node.children:
            return Node(node.value, [self.push_negation(node.children[0])])

        else:
            return node

    def transform_to_prenex(self, node=None):
        if node is None:
            node = self.root

        # FIRST ITERATION: collect independent Es
        independent_es = []
        def collect_independent_ex(node, under_universal=False):
            if not node.children:
                return node
            # Quantifiers
            if node.value.startswith("A"):
                node.children[0] = collect_independent_ex(node.children[0], True)
                return node
            elif node.value.startswith("E"):
                var = node.value[1:]
                if not under_universal:
                    independent_es.append(Node(node.value, []))
                    return collect_independent_ex(node.children[0], under_universal)
                else:
                    node.children[0] = collect_independent_ex(node.children[0], under_universal)
                    return node
            # Unary
            elif node.value == "~":
                node.children[0] = collect_independent_ex(node.children[0], under_universal)
                return node
            # Binary
            elif node.value in ("/\\", "\\/"):
                node.children[0] = collect_independent_ex(node.children[0], under_universal)
                node.children[1] = collect_independent_ex(node.children[1], under_universal)
                return node
            else:
                node.children = [collect_independent_ex(c, under_universal) for c in node.children]
                return node

        tree_after_first_pass = collect_independent_ex(node)

        # SECOND ITERATION: standard prenex transformation
        def hoist_remaining_quants(node):
            if not node.children:
                return node

            # Quantifier node
            if node.value.startswith(("A", "E")):
                node.children[0] = hoist_remaining_quants(node.children[0])
                return node
            # Unary
            elif node.value == "~":
                node.children[0] = hoist_remaining_quants(node.children[0])
                return node
            # Binary
            elif node.value in ("/\\", "\\/"):
                left = hoist_remaining_quants(node.children[0])
                right = hoist_remaining_quants(node.children[1])

                # extract top-level quantifiers
                left_quants, left_matrix = self._extract_quantifiers(left)
                right_quants, right_matrix = self._extract_quantifiers(right)

                combined_matrix = Node(node.value, [left_matrix, right_matrix])
                for q in reversed(left_quants + right_quants):
                    combined_matrix = Node(q.value, [combined_matrix])
                return combined_matrix
            else:
                node.children = [hoist_remaining_quants(c) for c in node.children]
                return node

        final_matrix = hoist_remaining_quants(tree_after_first_pass)

        # Attach independent Es at the top
        for q in reversed(independent_es):
            final_matrix = Node(q.value, [final_matrix])

        return final_matrix


    def _extract_quantifiers(self, node):
        """
        Recursively extract quantifiers at the top of a branch.
        """
        quants = []
        while node.value.startswith(("A", "E")) and node.children:
            quants.append(Node(node.value, []))
            node = node.children[0]
        return quants, node


    def standardize_variables(self, node, used_vars=None, var_map=None):
        if used_vars is None:
            used_vars = set()
        if var_map is None:
            var_map = {}

        if node.value.startswith(('A', 'E')) and node.children:
            quant = node.value[0]
            old_var = node.value[1:]
            new_var = old_var
            count = 1
            while new_var in used_vars:
                new_var = f"{old_var}_{count}"
                count += 1
            used_vars.add(new_var)
            var_map = var_map.copy()
            var_map[old_var] = new_var
            new_child = self.standardize_variables(node.children[0], used_vars, var_map)
            return Node(quant + new_var, [new_child])

        elif node.children:
            new_children = [self.standardize_variables(child, used_vars, var_map) for child in node.children]
            return Node(node.value, new_children)

        elif node.value in var_map:
            return Node(var_map[node.value])

        return node

    def skolemize(self, node, univ_scope=None, skolem_count=None):
        if univ_scope is None:
            univ_scope = []
        if skolem_count is None:
            skolem_count = [0]

        if node.value.startswith('A') and node.children:
            # Universal quantifier: add variable to scope
            var = node.value[1:].strip().replace(".", "")
            child = self.skolemize(node.children[0], univ_scope + [var], skolem_count)
            return Node(node.value, [child])

        elif node.value.startswith('E') and node.children:
            # Existential quantifier
            var = node.value[1:].strip().replace(".", "")
            index = skolem_count[0]
            skolem_count[0] += 1

            if len(univ_scope) > 0:
                # Skolem function: F0(x, y, ...)
                func_name = f"F{index}"
                skolem_term = Node(func_name, [Node(v) for v in univ_scope])
            else:
                # Skolem constant: C0, C1, ...
                const_name = f"C{index}"
                skolem_term = Node(const_name)

            # Replace **all occurrences of the existential variable** in the body
            def replace_var(n):
                if n.value == var:
                    return skolem_term
                elif n.children:
                    return Node(n.value, [replace_var(c) for c in n.children])
                else:
                    return n

            # First replace the variable, then recurse into the body
            skolemized_body = self.skolemize(
                replace_var(node.children[0]), univ_scope, skolem_count
            )
            return skolemized_body

        elif node.children:
            return Node(node.value, [self.skolemize(child, univ_scope, skolem_count) for child in node.children])

        return node

    def drop_universal_quantifiers(self, node):
        if node.value.startswith('A') and node.children:
            return self.drop_universal_quantifiers(node.children[0])
        elif node.children:
            return Node(node.value, [self.drop_universal_quantifiers(child) for child in node.children])
        else:
            return node

    def to_cnf(self, node):
        if node.value == '\\/':
            left = self.to_cnf(node.children[0])
            right = self.to_cnf(node.children[1])

            if left.value == '/\\':
                a, b = left.children
                return Node('/\\', [self.to_cnf(Node('\\/', [a, right])), self.to_cnf(Node('\\/', [b, right]))])
            elif right.value == '/\\':
                a, b = right.children
                return Node('/\\', [self.to_cnf(Node('\\/', [left, a])), self.to_cnf(Node('\\/', [left, b]))])
            else:
                return Node('\\/', [left, right])

        elif node.value == '/\\':
            left = self.to_cnf(node.children[0])
            right = self.to_cnf(node.children[1])
            return Node('/\\', [left, right])

        elif node.value == '~':
            return Node('~', [self.to_cnf(node.children[0])])

        elif node.children:
            return Node(node.value, [self.to_cnf(child) for child in node.children])

        return node  # literal

    def literal_from_node(self, n):
        negated = False
        if n.value == '~':
            negated = True
            n = n.children[0]

        pred_name = n.value
        args = [self._term_from_node(child) for child in n.children]
        return Literal(pred_name, args, negated)

    def to_clauses(self, node):
        def extract_conjuncts(n):
            if n.value == '/\\':
                return extract_conjuncts(n.children[0]) + extract_conjuncts(n.children[1])
            else:
                return [n]

        def extract_disjuncts(n):
            if n.value == '\\/':
                return extract_disjuncts(n.children[0]) + extract_disjuncts(n.children[1])
            else:
                return [n]

        conjuncts = extract_conjuncts(node)
        clauses = []

        for conj in conjuncts:
            disjuncts = extract_disjuncts(conj)
            clause = [self.literal_from_node(d) for d in disjuncts]
            clauses.append(clause)

        return clauses

    def _term_from_node(self, node):
        if node.children:

            return Function(
                node.value, [self._term_from_node(child) for child in node.children]
            )
        elif node.value[0].isupper():
            return Constant(node.value)
        elif node.value[0].islower():
            return Variable(node.value)
        else:
            raise ValueError(f"Unknown term node: {node.value}")

def parse_term(s):
    s = s.strip()
    if re.fullmatch(r"[a-z]", s):
        return Variable(s)
    elif re.fullmatch(r"[A-Za-z0-9_]+", s):
        return Constant(s)
    elif m := re.match(r"([a-zA-Z_][a-zA-Z0-9_]*)\((.*)\)", s):
        fname = m.group(1)
        arg_str = m.group(2)
        args = split_args(arg_str)
        return Function(fname, [parse_term(arg) for arg in args])
    else:
        raise ValueError(f"Unrecognized term: {s}")

def split_args(s):
    args = []
    depth = 0
    current = ''
    for ch in s:
        if ch == ',' and depth == 0:
            args.append(current.strip())
            current = ''
        else:
            if ch == '(':
                depth += 1
            elif ch == ')':
                depth -= 1
            current += ch
    if current:
        args.append(current.strip())
    return args

def parse_literal(s):
    s = s.strip()
    negated = s.startswith("~")
    if negated:
        s = s[1:].strip()
    m = re.match(r"([A-Za-z_][A-Za-z0-9_]*)\((.*)\)", s)
    if not m:
        raise ValueError(f"Invalid literal: {s}")
    predicate = m.group(1)
    arg_str = m.group(2)
    args = [parse_term(arg) for arg in split_args(arg_str)]
    return Literal(predicate, args, negated)

def parse_clause(clause_str):
    literals = [parse_literal(part) for part in clause_str.split('|')]
    return set(literals)


if __name__ == "__main__":
    formula = input("Please enter a formula: ")
    negated_formula = f"~({formula})"
    print("[bold]Negated formula:[/bold]", negated_formula)

    st = SyntaxTree()
    try:
        root = st.parse(negated_formula)
        print("[bold magenta]Parsed syntax tree:[/bold magenta]")
        print(root.to_rich_tree())

        root = st.eliminate_implications(root)
        print("[bold yellow]Removed implications:[/bold yellow]")
        print(root.to_rich_tree())

        root = st.push_negation(root)
        print("[bold red]Pushed negation:[/bold red]")
        print(root.to_rich_tree())

        root = st.standardize_variables(root)
        print("[bold blue]Standardized variables:[/bold blue]")
        print(root.to_rich_tree())

        st.root = root
        prenex = st.transform_to_prenex()
        print("[bold green]Prenex Normal Form:[/bold green]")
        print(prenex.to_rich_tree())

        skolemized = st.skolemize(prenex)
        print("[bold cyan]Skolem Normal Form:[/bold cyan]")
        print(skolemized.to_rich_tree())

        without_universals = st.drop_universal_quantifiers(skolemized)
        print("[bold bright_white]Without universal quantifiers:[/bold bright_white]")
        print(without_universals.to_rich_tree())

        cnf = st.to_cnf(without_universals)
        print("[bold bright_blue]CNF Form:[/bold bright_blue]")
        print(cnf.to_rich_tree())

        clauses = st.to_clauses(cnf)
        print("[bold bright_green]Clauses:[/bold bright_green]")
        for clause in clauses:
            print(clause)

        resolve_clauses(clauses)

    except Exception as e:
        print("Error:", e)
# ((A x. E y. P(x, y)) /\ (E z. Q(z))) -> (E w. (P(w, R(w)) \/ Q(k)))
# ((E a. P(a)) /\ (A x. E y. (Q(x, y) \/ R(x)))) -> (E z. (P(z) /\ Q(z)))
# ~(A x. E y. P(x, y) /\ A y. E z. P(y, z) /\ A z. E w. P(z, w))
# ~(A x.(~P(x) \/ E y. (Q(y) /\ R(x, y))))
# ~((E x. ~(P(x))-> Q(x,y)) /\ (~(P(f(z))) \/ ~Q(z,w))) (inconclusive infinite loop)
# ~(A x. P(x)) \/ P(f(x)) (occurence check)
# ~(A x. (P(x) -> E y. Q(y,x)))
# ~((E x. ~(P(x))-> Q(y)) /\ (~(P(v)) \/ ~Q(z))) (inconclusive infinite loop)