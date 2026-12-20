# Una constante menor para el problema de Zarankiewicz

Bernardo Quintero · [bernardo.quintero@gmail.com](mailto:bernardo.quintero@gmail.com)

[Artículo con suplemento](charlier-with-supplement.pdf) · [Artículo](charlier.pdf) · [Guía de la prueba formal](supplement.pdf) · [English](README.md)

Füredi preguntó si su cota superior era asintóticamente óptima para matrices cuadradas. El Teorema 1 da una respuesta negativa para todos los enteros fijos $t\ge 4$ y $s\ge t+2$. En esta notación se prohíbe una submatriz de unos con **$t$ filas y $s$ columnas**. Si $L=s-t+3$, obtenemos

$$
z(n,n;t,s)\le (L-\sqrt L)^{1/t}n^{2-1/t}+O_{t,s}(n^{2-2/t}).
$$

La [cota de Füredi](https://doi.org/10.1017/S0963548300001814) tenía el coeficiente $(L-2)^{1/t}$. Se conservan el exponente y el orden del error en el caso cuadrado. El Teorema 2 mejora del mismo modo la [cota espectral de Nikiforov](https://arxiv.org/abs/0903.5350). Para contar aristas de grafos ordinarios se divide el coeficiente matricial por dos.

## Por dónde empezar

Al fijar $t-2$ filas nos quedamos con las columnas en las que todas tienen un uno. Las filas restantes dan conjuntos que pueden tener tamaños muy distintos. El Lema 3 centra cada fila en su propia media y controla la suma de los tamaños. El Teorema 4 promedia la estimación sobre las filas fijadas.

La Proposición 6 aprovecha que los tamaños de las intersecciones son enteros. Para $K_{4,7}$ reduce el coeficiente matricial de $\sqrt 2$ a menos de $1.369576$. [Kraaijevanger](https://doi.org/10.1007/BF01389477) ya obtuvo la cúbica, las dos quínticas y los umbrales de momentos en el estudio de la monotonía absoluta. El artículo demuestra la positividad estricta que permite aplicar esos umbrales a filas desiguales y trasladarlos a matrices y grafos. La optimalidad se refiere a la clase de polinomios indicada en cada resultado. La constante extremal exacta para $K_{4,7}$ sigue abierta.

## Alcance de la formalización

El [suplemento](supplement.pdf) explica una segunda demostración en Lean 4.34.1. Para cada coeficiente estrictamente superior al obtenido demuestra la desigualdad a partir de cierto tamaño, incluida la mejora cúbica para todo el rango de parámetros. En matrices rectangulares se exige que tanto $n$ como $m/n^{1-1/t}$ sean suficientemente grandes. El artículo demuestra por separado los órdenes de error, la estimación general de normas de operadores, los resultados de grado superior y la optimalidad dentro del método.

Las [definiciones y los enunciados](validation/report/statements.txt) permiten comprobar los cuantificadores. Los puntos de entrada en `Zara` son `zarankiewicz`, `turan`, `spectral`, `strict_improvement`, `integer_refinement` y `four_seven_all`. Para el último se usa el racional $3.518392309$, ligeramente mayor que la raíz de la cúbica.

El [procedimiento de reproducción](README.md#reproduction) incluye los ejemplos en aritmética racional y la construcción de los PDF. La [guía de verificación](validation/README.md) explica cómo revisar los 51 resultados exportados, sus dependencias y los controles negativos.

## Divulgación y licencia

The author used AI in the research, Lean formalization, verification and writing of this work.

[Licencia Apache 2.0](LICENSE)
