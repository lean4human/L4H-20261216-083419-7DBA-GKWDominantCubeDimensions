# Dominant dimensions of coordinate partitions over finite alphabets

## Original statement

Fix $q\ge2$ and $D\subseteq\mathbb N$ containing a positive integer. Let $\beta=\max_{r\in D}r/q^r$. Then $\log f_D^{(q)}(d)/(q^d\log d)\to\beta$. In a uniform such partition the fraction of vertices covered by maximizing dimensions tends to one in probability.

## Source or original work

Guo, Kuang and Wang give the proof in the cited edition.

## Definitions and assumptions

A coordinate subcube of $[q]^d$ fixes some coordinates and leaves the others free. Its dimension is the number free. Write $f_D^{(q)}(d)$ for partitions allowing dimensions in $D$, omitting the subscript for unrestricted dimensions.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 5, Corollary 1.6

Corollary 1.6 . Fix q\geq 2 and a set \mathcal{D}\subseteq\mathbb{Z}_{\geq 0} containing a positive integer. Write \beta=\max_{r\in\mathcal{D}}r/q^{r} and I=\{r\in\mathcal{D}:r/q^{r}=\beta\} . Then \log f^{(q)}_{\mathcal{D}}(d)=(\beta+o(1))q^{d}\log d . In a uniformly random partition, parts with dimensions in I cover all but o(q^{d}) vertices with probability tending to one.
