# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Meddaugh–Stephens Question 5.4 on Shadowing Characterizations of Quasi-Finite Type

## Original statement

    Meddaugh and Stephens ask whether quasi-finite type can be characterized by a shadowing property. Prove the following equivalence for both two-sided and forward subshifts over finite alphabets.
    
    Let $X$ be a closed shift-invariant subset of $A^{\mathbb Z}$ or $A^{\mathbb N}$, where $A$ is finite and discrete and $\mathbb N$ contains zero for time and coordinate indices. Write $\sigma$ for the left shift and let $d$ be a metric on $X$ compatible with the product topology restricted to $X$.
    
    By Definition 3.5, $X$ is of **quasi-finite type** if there is a positive integer $M$ such that whenever $uw$ and $wv$ occur in $X$ and $|w|\ge M$, there is a word $w'$ with $|w'|=|w|$ such that $uw'v$ occurs in $X$.
    
    The proposed **uniform shadowing of a single jump** means that for every $\varepsilon>0$ there are $\delta>0$ and a positive integer $L$, with the following property.
    
    - **Two-sided subshifts.** Whenever $x,y\in X$ and $d(x,y)<\delta$, there is one $z\in X$ such that $d(\sigma^t z,\sigma^t x)<\varepsilon$ for every integer $t\le-L$ and $d(\sigma^t z,\sigma^t y)<\varepsilon$ for every integer $t\ge L$. The pseudo-orbit uses the orbit of $x$ through time $-1$ and the orbit of $y$ from time $0$.
    - **Forward subshifts.** For every jump time $s\in\mathbb N$ and every $x,y\in X$ with $d(\sigma^s x,y)<\delta$, there is one $z\in X$ such that $d(\sigma^t z,\sigma^t x)<\varepsilon$ for every $t\in\mathbb N$ with $t+L\le s$, and $d(\sigma^t z,\sigma^{t-s}y)<\varepsilon$ for every $t\in\mathbb N$ with $t\ge s+L$. The pseudo-orbit follows the orbit of $x$ up to the jump and starts the orbit of $y$ at time $s$.
    
    Show that, for each such $X$ and each compatible $d$, $X$ is of quasi-finite type if and only if it has the corresponding single-jump shadowing property.
    

## Source or original work

    Jonathan Meddaugh and Elyssa Stephens, Shadowing with small diameter sets of bounded cardinality, arXiv:2509.04312v1 [math.DS], 4 September 2025. Section 5, Question 5.4, Section 2 on shift spaces, and Definition 3.5.

## Definitions and assumptions

    Use a finite discrete alphabet and the product topology on configurations. For the two-sided case all integer shifts preserve $X$. For the forward case all nonnegative shifts preserve $X$, which also covers surjective forward subshifts. The literal infimum formula printed in Section 2 gives zero for distinct configurations. Use a genuine compatible metric, as required by the paper's compact metric setting.
    
    The Lean word conditions allow zero lengths for convenience. Empty exterior words are automatic by reusing the common bridge, and a zero threshold may be increased to one. The tracer comparisons use the original time coordinate, with a tolerance and cutoff independent of the pair and, for forward subshifts, of the jump time.
    
